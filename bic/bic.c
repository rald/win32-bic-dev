#ifndef _WIN32_WINNT
#define _WIN32_WINNT 0x0600
#endif

#include <winsock2.h>
#include <ws2tcpip.h>
#include <windows.h>
#include <shellapi.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define BIC_VERSION "0.2.0-win32"
#define MAX_HIST 1024
#define MAX_WRAP 8192
#define IN_SZ 1024
#define IH_MAX 200
#define SEND_SZ 16384
#define IRC_LINE 512
#define IRC_PAY (IRC_LINE - 2)
#define NAMES_MAX 512
#define NICK_TOK 128

#define WM_IRC_SOCK (WM_APP + 1)
#define IDC_INPUT    101
#define IDM_COPY     201
#define IDM_COPY_ALL 202
#define IDM_CLEAR    203

enum { P_CHAT = 1, P_IN, P_SELF, P_STAT };

typedef struct { char t[1024]; short p; } Entry;
typedef struct { char t[512]; short p; } WLine;
typedef struct { char e[IH_MAX][IN_SZ], draft[IN_SZ]; int cnt, start, pos, dlen; } IHist;
typedef struct { char b[SEND_SZ]; int len; } SQ;

/* Connection & UI state */
static const char *srv = "irc.libera.chat", *prt = "6667", *pass = NULL;
static char nbuf[32] = "bic-user-0000", tbuf[128] = "";
static const char *nick = nbuf, *chan = tbuf;

static HWND g_hwnd = NULL, g_input = NULL;
static WNDPROC g_orig_input_proc = NULL;
static HFONT g_font = NULL;
static COLORREF g_bg_chat   = RGB(0x10, 0x12, 0x16);
static COLORREF g_bg_in     = RGB(0x1C, 0x24, 0x2B);
static COLORREF g_bg_scroll = RGB(0x20, 0x25, 0x2E);
static COLORREF g_bg_sel    = RGB(0x2B, 0x4C, 0x7E);
static HBRUSH g_br_chat = NULL, g_br_in = NULL, g_br_scroll = NULL, g_br_sel = NULL;

static SOCKET g_sock = INVALID_SOCKET;
static int g_sock_connected = 0;
static char g_rbuf[512], g_lbuf[IRC_LINE + 1];
static int g_llen = 0;

static Entry hbuf[MAX_HIST]; static int hcnt, hstart;
static WLine wbuf[MAX_WRAP]; static int wcnt, soff;
static IHist g_ih = { .pos = -1 };
static SQ sq;
static char nchan[128], nnicks[NAMES_MAX][NICK_TOK]; static int ncnt;

static int g_line_h = 18;
static int g_in_h = 28;
static int g_wrap_cols = 80;

#define SB_WIDTH 10
static int g_sb_drag = 0;
static int g_sb_drag_off = 0;
static HBRUSH g_br_thumb = NULL;

/* Chat selection state (in wrapped-line indices & character offsets) */
static int g_sel_active = 0;
static int g_sel_dragging = 0;
static int g_sel_anchor_line = -1, g_sel_anchor_col = 0;
static int g_sel_end_line = -1, g_sel_end_col = 0;

/* Best-effort dark titlebar on Windows 10/11 without extra link libs */
static void apply_dark_titlebar(HWND hwnd) {
    HMODULE dwm = GetModuleHandleA("dwmapi.dll");
    if (!dwm) dwm = LoadLibraryA("dwmapi.dll");
    if (!dwm) return;
    typedef HRESULT (WINAPI *PFN_DwmSetWindowAttribute)(HWND, DWORD, LPCVOID, DWORD);
    PFN_DwmSetWindowAttribute fn =
        (PFN_DwmSetWindowAttribute)GetProcAddress(dwm, "DwmSetWindowAttribute");
    if (!fn) return;
    BOOL dark = TRUE;
    const DWORD DWMWA_USE_IMMERSIVE_DARK_MODE_20 = 20;
    const DWORD DWMWA_USE_IMMERSIVE_DARK_MODE_19 = 19;
    HRESULT hr = fn(hwnd, DWMWA_USE_IMMERSIVE_DARK_MODE_20, &dark, sizeof(dark));
    if (hr < 0) {
        fn(hwnd, DWMWA_USE_IMMERSIVE_DARK_MODE_19, &dark, sizeof(dark));
    }
}

/* String & input helpers */
static int is_asc(unsigned char c) { return c >= 0x20 && c <= 0x7E; }
static int is_word_ch(unsigned char c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
           (c >= '0' && c <= '9') || c == '_';
}
static int word_left(const char *b, int cur) {
    while (cur > 0 && !is_word_ch((unsigned char)b[cur - 1])) cur--;
    while (cur > 0 &&  is_word_ch((unsigned char)b[cur - 1])) cur--;
    return cur;
}
static const char *sp_skip(const char *p) { while (p && *p == ' ') p++; return p; }
static int tok_cpy(const char *p, char *o, size_t n, size_t *olen) {
    size_t k = 0;
    while (p[k] && p[k] != ' ' && p[k] != '\r' && p[k] != '\n' && k + 1 < n) k++;
    if (!k) return 0;
    memcpy(o, p, k); o[k] = '\0';
    if (olen) *olen = k;
    return 1;
}
static void set_str(char *dst, size_t n, const char *s, const char **alias) {
    if (s && *s) { snprintf(dst, n, "%s", s); if (alias) *alias = dst; }
}
static void sanitize(const char *s, char *d, size_t n) {
    size_t j = 0; if (!d || !n) return;
    for (size_t i = 0; s && s[i] && j + 1 < n; i++) {
        unsigned char c = (unsigned char)s[i];
        if (c == 0x03) {
            i++; int f = 0;
            while (f < 2 && s[i] >= '0' && s[i] <= '9') { i++; f++; }
            if (f && s[i] == ',' && s[i + 1] >= '0' && s[i + 1] <= '9') {
                i++; int b = 0; while (b < 2 && s[i] >= '0' && s[i] <= '9') { i++; b++; }
            }
            i--; continue;
        }
        d[j++] = (c == '\t') ? ' ' : (is_asc(c) ? (char)c : '?');
    }
    d[j] = '\0';
}

/* Now-playing reader (%TEMP%\bmp.txt) */
static int read_now_playing(char *dst, size_t n) {
    if (!dst || n < 2) return 0;
    char dir[MAX_PATH] = {0}, path[MAX_PATH * 2] = {0};
    DWORD dl = GetTempPathA(sizeof(dir), dir);
    if (dl > 0 && dl < sizeof(dir)) {
        snprintf(path, sizeof(path), "%sbmp.txt", dir);
    } else {
        const char *env_temp = getenv("TEMP");
        if (!env_temp || !*env_temp) return 0;
        size_t el = strlen(env_temp);
        char sep = (env_temp[el - 1] == '\\' || env_temp[el - 1] == '/') ? '\0' : '\\';
        if (sep) snprintf(path, sizeof(path), "%s%cbmp.txt", env_temp, sep);
        else snprintf(path, sizeof(path), "%sbmp.txt", env_temp);
    }

    FILE *fp = fopen(path, "rb");
    if (!fp) return 0;
    char raw[512] = {0};
    char *ok = fgets(raw, sizeof(raw), fp);
    fclose(fp);
    if (!ok) return 0;

    size_t len = strlen(raw);
    while (len > 0 && (raw[len - 1] == '\r' || raw[len - 1] == '\n')) raw[--len] = '\0';
    const char *p = sp_skip(raw);
    if (!*p) return 0;
    sanitize(p, dst, n);
    return dst[0] != '\0';
}

/* Chat area metrics & wrapping */
static int chat_height_px(HWND hwnd) {
    RECT rc;
    GetClientRect(hwnd, &rc);
    int h = (rc.bottom - rc.top) - g_in_h;
    return h > 1 ? h : 1;
}
static int vis_rows(HWND hwnd) {
    int h = chat_height_px(hwnd);
    int r = h / (g_line_h > 0 ? g_line_h : 18);
    if (soff > 0 && r > 1) r -= 1;
    return r > 1 ? r : 1;
}
static int max_soff(HWND hwnd) {
    int m = wcnt - vis_rows(hwnd);
    return m > 0 ? m : 0;
}
static void update_scrollbar(HWND hwnd) {
    if (hwnd) InvalidateRect(hwnd, NULL, FALSE);
}
static void get_sb_thumb(HWND hwnd, RECT *track, RECT *thumb) {
    RECT rc; GetClientRect(hwnd, &rc);
    int ch = chat_height_px(hwnd);
    SetRect(track, rc.right - SB_WIDTH, 0, rc.right, ch);

    int vr = vis_rows(hwnd);
    if (wcnt <= vr || ch <= 0) {
        SetRectEmpty(thumb);
        return;
    }
    int max_s = max_soff(hwnd);
    int th = (int)((long long)ch * vr / wcnt);
    if (th < 24) th = 24;
    if (th > ch) th = ch;

    int range_px = ch - th;
    int pos = max_s > 0 ? (int)((long long)(max_s - soff) * range_px / max_s) : 0;
    SetRect(thumb, track->left + 2, pos + 2, track->right - 2, pos + th - 2);
}

/* Clipboard & selection helpers */
static void clear_selection(void) {
    g_sel_active = 0;
    g_sel_dragging = 0;
    g_sel_anchor_line = g_sel_end_line = -1;
    g_sel_anchor_col = g_sel_end_col = 0;
}
static void get_norm_selection(int *l0, int *c0, int *l1, int *c1) {
    if (g_sel_anchor_line < g_sel_end_line ||
        (g_sel_anchor_line == g_sel_end_line && g_sel_anchor_col <= g_sel_end_col)) {
        *l0 = g_sel_anchor_line; *c0 = g_sel_anchor_col;
        *l1 = g_sel_end_line;    *c1 = g_sel_end_col;
    } else {
        *l0 = g_sel_end_line;    *c0 = g_sel_end_col;
        *l1 = g_sel_anchor_line; *c1 = g_sel_anchor_col;
    }
}
static int copy_text_to_clipboard(HWND hwnd, const char *txt) {
    if (!txt || !*txt) return 0;
    size_t len = strlen(txt) + 1;
    HGLOBAL hmem = GlobalAlloc(GMEM_MOVEABLE, len);
    if (!hmem) return 0;
    void *ptr = GlobalLock(hmem);
    if (!ptr) { GlobalFree(hmem); return 0; }
    memcpy(ptr, txt, len);
    GlobalUnlock(hmem);

    if (!OpenClipboard(hwnd)) { GlobalFree(hmem); return 0; }
    EmptyClipboard();
    if (!SetClipboardData(CF_TEXT, hmem)) {
        CloseClipboard();
        GlobalFree(hmem);
        return 0;
    }
    CloseClipboard();
    return 1;
}
static int copy_selected_chat(HWND hwnd) {
    if (!g_sel_active || wcnt <= 0) return 0;
    int l0, c0, l1, c1;
    get_norm_selection(&l0, &c0, &l1, &c1);
    if (l0 < 0) l0 = 0;
    if (l1 >= wcnt) l1 = wcnt - 1;
    if (l0 > l1) return 0;

    size_t cap = (size_t)(l1 - l0 + 1) * 516 + 1;
    char *buf = (char *)malloc(cap);
    if (!buf) return 0;
    size_t pos = 0;

    for (int i = l0; i <= l1; i++) {
        int len = (int)strlen(wbuf[i].t);
        int sc = (i == l0) ? c0 : 0;
        int ec = (i == l1) ? c1 : len;
        if (sc < 0) sc = 0;
        if (ec > len) ec = len;
        if (ec > sc) {
            size_t n = (size_t)(ec - sc);
            memcpy(buf + pos, wbuf[i].t + sc, n);
            pos += n;
        }
        if (i < l1) {
            buf[pos++] = '\r';
            buf[pos++] = '\n';
        }
    }
    buf[pos] = '\0';

    int ok = (pos > 0) && copy_text_to_clipboard(hwnd, buf);
    free(buf);
    return ok;
}
static int copy_all_chat(HWND hwnd) {
    if (wcnt <= 0) return 0;
    size_t cap = (size_t)wcnt * 516 + 1;
    char *buf = (char *)malloc(cap);
    if (!buf) return 0;
    size_t pos = 0;
    for (int i = 0; i < wcnt; i++) {
        size_t n = strlen(wbuf[i].t);
        memcpy(buf + pos, wbuf[i].t, n);
        pos += n;
        if (i + 1 < wcnt) {
            buf[pos++] = '\r';
            buf[pos++] = '\n';
        }
    }
    buf[pos] = '\0';
    int ok = (pos > 0) && copy_text_to_clipboard(hwnd, buf);
    free(buf);
    return ok;
}
static void hit_test_chat(HWND hwnd, POINT pt, int *out_line, int *out_col) {
    int vr = vis_rows(hwnd);
    int end_i = wcnt - soff; if (end_i < 0) end_i = 0;
    int start_i = end_i - vr; if (start_i < 0) start_i = 0;

    int row = (pt.y - 2) / (g_line_h > 0 ? g_line_h : 18);
    if (row < 0) row = 0;
    int line_idx = start_i + row;
    if (wcnt <= 0) { *out_line = -1; *out_col = 0; return; }
    if (line_idx >= wcnt) line_idx = wcnt - 1;
    if (line_idx < 0) line_idx = 0;

    HDC hdc = GetDC(hwnd);
    HFONT old = (HFONT)SelectObject(hdc, g_font);
    const char *t = wbuf[line_idx].t;
    int len = (int)strlen(t);
    int x = pt.x - 8;
    int col = 0;
    if (x <= 0) {
        col = 0;
    } else {
        int lo = 0, hi = len;
        while (lo < hi) {
            int mid = (lo + hi + 1) / 2;
            SIZE sz = {0};
            GetTextExtentPoint32A(hdc, t, mid, &sz);
            if (sz.cx <= x) lo = mid;
            else hi = mid - 1;
        }
        col = lo;
    }
    SelectObject(hdc, old);
    ReleaseDC(hwnd, hdc);

    *out_line = line_idx;
    *out_col = col;
}

static void push_wrap(short p, const char *s, int len) {
    if (len < 0) len = 0;
    if (len >= (int)sizeof(wbuf[0].t)) len = (int)sizeof(wbuf[0].t) - 1;
    int i = wcnt < MAX_WRAP ? wcnt++ : (memmove(wbuf, wbuf + 1, sizeof(WLine) * (MAX_WRAP - 1)), MAX_WRAP - 1);
    if (len > 0) memcpy(wbuf[i].t, s, (size_t)len);
    wbuf[i].t[len] = '\0';
    wbuf[i].p = p;
}
static void wrap_text(short p, const char *t, int cols) {
    if (cols < 8) cols = 8;
    if (!t || !*t) { push_wrap(p, "", 0); return; }
    int tot = (int)strlen(t), pos = 0;
    while (pos < tot) {
        int i = pos, sp = -1;
        while (i < tot && i - pos < cols) { if (t[i] == ' ') sp = i; i++; }
        if (i >= tot) { push_wrap(p, t + pos, tot - pos); break; }
        int seg = (sp > pos) ? (sp - pos) : (i > pos ? i - pos : 1);
        push_wrap(p, t + pos, seg);
        pos += seg;
        while (pos < tot && t[pos] == ' ') pos++;
    }
}
static void rebuild_wrap(HWND hwnd) {
    HDC hdc = GetDC(hwnd);
    HFONT old = (HFONT)SelectObject(hdc, g_font);
    RECT rc; GetClientRect(hwnd, &rc);
    int w = (rc.right - rc.left) - SB_WIDTH - 16;
    if (w < 40) w = 40;
    TEXTMETRICA tm; GetTextMetricsA(hdc, &tm);
    g_line_h = tm.tmHeight + tm.tmExternalLeading + 2;
    if (g_line_h < 14) g_line_h = 14;
    g_wrap_cols = tm.tmAveCharWidth > 0 ? (w / tm.tmAveCharWidth) : 80;
    if (g_wrap_cols < 16) g_wrap_cols = 16;
    SelectObject(hdc, old);
    ReleaseDC(hwnd, hdc);

    wcnt = 0;
    for (int i = 0; i < hcnt; i++) {
        Entry *e = &hbuf[(hstart + i) % MAX_HIST];
        wrap_text(e->p, e->t, g_wrap_cols);
    }
    clear_selection();
    if (soff > max_soff(hwnd)) soff = max_soff(hwnd);
    update_scrollbar(hwnd);
}
static void rec_hist(short p, const char *t) {
    int i = hcnt < MAX_HIST
        ? (hstart + hcnt++) % MAX_HIST
        : (hstart = (hstart + 1) % MAX_HIST, (hstart + MAX_HIST - 1) % MAX_HIST);
    snprintf(hbuf[i].t, sizeof(hbuf[i].t), "%s", t);
    hbuf[i].p = p;
    int prev = wcnt;
    wrap_text(p, hbuf[i].t, g_wrap_cols);
    int add = wcnt - prev; if (add < 1) add = 1;
    if (soff > 0) {
        soff += add;
        if (soff >= wcnt) soff = wcnt > 0 ? wcnt - 1 : 0;
    }
    if (g_hwnd) {
        update_scrollbar(g_hwnd);
        InvalidateRect(g_hwnd, NULL, FALSE);
    }
}
static void add_line(short p, const char *t) {
    char c[1024]; sanitize(t, c, sizeof(c));
    rec_hist(p, c);
}
static void add_stat(const char *fmt, ...) {
    char m[512]; va_list a; va_start(a, fmt);
    vsnprintf(m, sizeof(m), fmt, a); va_end(a);
    add_line(P_STAT, m);
}
static void clear_chat(void) {
    hcnt = hstart = wcnt = soff = 0;
    clear_selection();
    if (g_hwnd) {
        update_scrollbar(g_hwnd);
        InvalidateRect(g_hwnd, NULL, FALSE);
    }
}

/* Input history */
static int step_hist(IHist *h, int dir, char *b, int *len, int *cur) {
    if (dir > 0) {
        if (!h->cnt) return 0;
        if (h->pos == -1) {
            int cl = *len < IN_SZ ? *len : IN_SZ - 1;
            memcpy(h->draft, b, (size_t)cl); h->draft[cl] = '\0'; h->dlen = cl; h->pos = 0;
        } else if (h->pos + 1 < h->cnt) h->pos++;
        else return 0;
        snprintf(b, IN_SZ, "%s", h->e[(h->start + h->cnt - 1 - h->pos) % IH_MAX]);
    } else {
        if (h->pos < 0) return 0;
        if (--h->pos >= 0) snprintf(b, IN_SZ, "%s", h->e[(h->start + h->cnt - 1 - h->pos) % IH_MAX]);
        else { memcpy(b, h->draft, (size_t)h->dlen + 1); *len = h->dlen; if (*cur > *len) *cur = *len; return 1; }
    }
    *len = (int)strlen(b); *cur = *len;
    return 1;
}

/* Network & IRC protocol */
static int flush_q(SOCKET s) {
    while (sq.len > 0) {
        int n = send(s, sq.b, sq.len, 0);
        if (n > 0) {
            if (n < sq.len) memmove(sq.b, sq.b + n, (size_t)(sq.len - n));
            sq.len -= n;
        } else if (n == SOCKET_ERROR) {
            int e = WSAGetLastError();
            if (e == WSAEWOULDBLOCK || e == WSAEINTR) return 0;
            add_stat("[send() failed: %d]", e);
            return -1;
        } else return 0;
    }
    return 1;
}
static int enq_send(SOCKET s, const char *d, int len) {
    if (s == INVALID_SOCKET || !d || len <= 0) return 1;
    if (sq.len + len > (int)sizeof(sq.b)) {
        if (flush_q(s) < 0) return -1;
        int av = (int)sizeof(sq.b) - sq.len;
        if (av <= 0) { add_stat("[Send buffer full]"); return -1; }
        if (len > av) len = av;
    }
    memcpy(sq.b + sq.len, d, (size_t)len);
    sq.len += len;
    return flush_q(s);
}
static void send_raw(SOCKET s, const char *line) {
    if (!line) return;
    char san[IRC_PAY + 1], wire[IRC_LINE + 1]; size_t j = 0;
    for (size_t i = 0; line[i] && j < IRC_PAY; i++) if (is_asc((unsigned char)line[i])) san[j++] = line[i];
    san[j] = '\0';
    int n = snprintf(wire, sizeof(wire), "%s\r\n", san);
    if (n > 0 && n < (int)sizeof(wire)) enq_send(s, wire, n);
}
static const char *strip_pfx(const char *line, char *snd, size_t n) {
    const char *p = line; snprintf(snd, n, "unknown");
    if (*p == '@') { const char *s = strchr(p, ' '); if (!s) return NULL; p = sp_skip(s + 1); }
    if (*p == ':') {
        p++; const char *s = strchr(p, ' '); if (!s) return NULL;
        const char *b = p; while (b < s && *b != '!') b++;
        size_t kl = (size_t)(b > p ? b - p : s - p); if (kl >= n) kl = n - 1;
        memcpy(snd, p, kl); snd[kl] = '\0'; p = sp_skip(s + 1);
    }
    return p;
}
static int nrank(const char *t) {
    if (!t || !*t) return 99;
    const char *f = strchr("~&@%+", t[0]);
    return f ? (int)(f - "~&@%+") : 5;
}
static int cmp_names(const void *a, const void *b) {
    const char *x = (const char *)a, *y = (const char *)b;
    int rx = nrank(x), ry = nrank(y);
    if (rx != ry) return rx < ry ? -1 : 1;
    int c = _stricmp(rx < 5 ? x + 1 : x, ry < 5 ? y + 1 : y);
    return c ? c : strcmp(x, y);
}
static void flush_names(void) {
    const char *lbl = *nchan ? nchan : (*chan ? chan : "(channel)");
    if (!ncnt) { add_stat("[NAMES %s: no users listed]", lbl); nchan[0] = '\0'; return; }
    qsort(nnicks, (size_t)ncnt, sizeof(nnicks[0]), cmp_names);
    add_stat("[NAMES %s (%d)]", lbl, ncnt);
    const char *grp[] = {"Owners (~)", "Admins (&)", "Ops (@)", "Half-ops (%)", "Voiced (+)", "Users"};
    for (int i = 0; i < ncnt; ) {
        int rk = nrank(nnicks[i]), st = i; while (i < ncnt && nrank(nnicks[i]) == rk) i++;
        char row[512]; int n = snprintf(row, sizeof(row), "  [%s %d] ", grp[rk], i - st);
        size_t pos = n > 0 ? (size_t)n : 0;
        for (int g = st; g < i; g++) {
            const char *br = nrank(nnicks[g]) < 5 ? nnicks[g] + 1 : nnicks[g];
            size_t need = strlen(br) + (g > st ? 2 : 0);
            if (pos + need + 1 >= sizeof(row)) {
                add_line(P_CHAT, row); pos = (size_t)snprintf(row, sizeof(row), "    %s", br);
            } else pos += (size_t)snprintf(row + pos, sizeof(row) - pos, "%s%s", g > st ? ", " : "", br);
        }
        if (pos) add_line(P_CHAT, row);
    }
    nchan[0] = '\0'; ncnt = 0;
}
static int handle_names(const char *line) {
    char s[128]; const char *p = strip_pfx(line, s, sizeof(s)); if (!p) return 0;
    if (!strncmp(p, "353 ", 4)) {
        const char *sp = strchr(sp_skip(p + 4), ' '); if (!sp) return 1;
        p = sp_skip(sp + 1); if (*p == '=' || *p == '*' || *p == '@') p = sp_skip(p + 1);
        sp = strchr(p, ' '); if (!sp) return 1;
        size_t cl = (size_t)(sp - p);
        if (cl && cl < sizeof(nchan)) {
            if (*nchan && strncmp(nchan, p, cl) && ncnt) flush_names();
            memcpy(nchan, p, cl); nchan[cl] = '\0';
        }
        p = sp_skip(sp + 1); if (*p == ':') p++;
        while (*(p = sp_skip(p))) {
            char tk[NICK_TOK]; size_t tl = 0; if (!tok_cpy(p, tk, sizeof(tk), &tl)) break;
            if (ncnt < NAMES_MAX) snprintf(nnicks[ncnt++], sizeof(nnicks[0]), "%s", tk);
            p += tl;
        }
        return 1;
    }
    if (!strncmp(p, "366 ", 4)) {
        const char *sp = strchr(sp_skip(p + 4), ' ');
        if (sp) {
            char ct[128];
            if (tok_cpy(sp_skip(sp + 1), ct, sizeof(ct), NULL) && !*nchan) snprintf(nchan, sizeof(nchan), "%s", ct);
        }
        flush_names(); return 1;
    }
    return 0;
}
static void fmt_ts(char *dst, size_t n) {
    time_t now = time(NULL);
    struct tm *tmv = localtime(&now);
    if (!tmv) { snprintf(dst, n, "[??:??:?? ??]"); return; }
    strftime(dst, n, "[%I:%M:%S %p]", tmv);
}
static void handle_irc(SOCKET s, char *line) {
    size_t l = strlen(line);
    while (l && (line[l - 1] == '\r' || line[l - 1] == '\n')) line[--l] = '\0';
    if (!l || handle_names(line)) return;
    if (!strncmp(line, "PING ", 5)) {
        char pg[1040];
        snprintf(pg, sizeof(pg), "PONG %s", line + 5);
        send_raw(s, pg);
        return;
    }
    char ts[32]; fmt_ts(ts, sizeof(ts));
    char snd[128], out[1024], c1[128], c2[128]; size_t k1 = 0, k2 = 0;
    const char *p = strip_pfx(line, snd, sizeof(snd));
    if (p && !strncmp(p, "PRIVMSG ", 8)) {
        const char *arg = sp_skip(p + 8), *te = strchr(arg, ' ');
        if (te && (size_t)(te - arg) < sizeof(c1)) {
            size_t tl = (size_t)(te - arg); memcpy(c1, arg, tl); c1[tl] = '\0';
            const char *m = sp_skip(te + 1); if (*m == ':') m++;
            snprintf(out, sizeof(out), "--> %s %s <%s> %s", ts, c1[0] == '#' ? c1 : nick, snd, m);
        } else snprintf(out, sizeof(out), "--> %s %s", ts, line);
    } else if (p && !strncmp(p, "JOIN ", 5)) {
        const char *a = sp_skip(p + 5); if (*a == ':') a++;
        if (tok_cpy(a, c1, sizeof(c1), NULL)) snprintf(out, sizeof(out), "--> %s %s * %s has joined", ts, c1, snd);
        else snprintf(out, sizeof(out), "--> %s %s", ts, line);
    } else if (p && !strncmp(p, "PART ", 5)) {
        const char *a = sp_skip(p + 5); if (*a == ':') a++;
        if (tok_cpy(a, c1, sizeof(c1), &k1)) {
            const char *r = sp_skip(a + k1); if (*r == ':') r++;
            snprintf(out, sizeof(out), "--> %s %s * %s has left (%s)", ts, c1, snd, *r ? r : "Left");
        } else snprintf(out, sizeof(out), "--> %s %s", ts, line);
    } else if (p && !strncmp(p, "QUIT", 4) && (!p[4] || p[4] == ' ')) {
        const char *r = sp_skip(p + 4); if (*r == ':') r++;
        snprintf(out, sizeof(out), "--> %s * %s has quit (%s)", ts, snd, *r ? r : "Quit");
    } else if (p && !strncmp(p, "NICK", 4) && (!p[4] || p[4] == ' ')) {
        const char *a = sp_skip(p + 4); if (*a == ':') a++;
        if (tok_cpy(a, c1, sizeof(c1), NULL)) {
            if (!strcmp(snd, nick)) set_str(nbuf, sizeof(nbuf), c1, &nick);
            snprintf(out, sizeof(out), "--> %s * %s is now known as %s", ts, snd, c1);
        } else snprintf(out, sizeof(out), "--> %s %s", ts, line);
    } else if (p && !strncmp(p, "KICK ", 5)) {
        const char *a = sp_skip(p + 5);
        if (tok_cpy(a, c1, sizeof(c1), &k1) && tok_cpy(sp_skip(a + k1), c2, sizeof(c2), &k2)) {
            const char *r = sp_skip(sp_skip(a + k1) + k2); if (*r == ':') r++;
            snprintf(out, sizeof(out), "--> %s %s * %s was kicked by %s (%s)", ts, c1, c2, snd, *r ? r : "Kicked");
        } else snprintf(out, sizeof(out), "--> %s %s", ts, line);
    } else snprintf(out, sizeof(out), "--> %s %s", ts, line);
    add_line(P_CHAT, out);
}
static void send_pm(SOCKET s, const char *dst, const char *txt, int pm) {
    if (!dst || !*dst || !txt || !*txt) return;
    int maxm = IRC_PAY - 8 - (int)strlen(dst) - 2;
    if (maxm < 1) { add_stat("[Target too long]"); return; }
    int tot = (int)strlen(txt), pos = 0;
    while (pos < tot) {
        int cut = tot - pos > maxm ? maxm : tot - pos;
        if (tot - pos > maxm) for (int i = cut - 1; i > 0; i--) if (txt[pos + i] == ' ') { cut = i; break; }
        char part[IRC_PAY + 1], wire[IRC_LINE + 1], lo[1280], ts[32];
        memcpy(part, txt + pos, (size_t)cut); part[cut] = '\0';
        snprintf(wire, sizeof(wire), "PRIVMSG %s :%s", dst, part);
        send_raw(s, wire);
        fmt_ts(ts, sizeof(ts));
        if (pm) snprintf(lo, sizeof(lo), "<-- %s %s -> %s: %s", ts, nick, dst, part);
        else snprintf(lo, sizeof(lo), "<-- %s %s <%s> %s", ts, chan, nick, part);
        add_line(P_SELF, lo);
        pos += cut; while (pos < tot && txt[pos] == ' ') pos++;
    }
}

/* Command dispatch */
static int on_cmd(SOCKET s, const char *c) {
    if (!strcmp(c, "b") || !strncmp(c, "b ", 2)) {
        if (!*chan) { add_stat("[No active target; use :j #channel or :s target]"); return 0; }
        char now_playing[512];
        if (!read_now_playing(now_playing, sizeof(now_playing))) {
            add_stat("[NowPlaying unavailable: %%TEMP%%\\bmp.txt missing or empty]");
            return 0;
        }
        char msg[600];
        snprintf(msg, sizeof(msg), "is now listening to %s", now_playing);
        send_pm(s, chan, msg, 0);
        return 0;
    }
    if (!strcmp(c, "c") || !strncmp(c, "c ", 2)) { clear_chat(); return 0; }
    if (!strncmp(c, "j ", 2)) {
        const char *a = sp_skip(c + 2);
        if (*a) {
            char wr[256], to[128]; snprintf(wr, sizeof(wr), "JOIN %s", a); send_raw(s, wr);
            set_str(tbuf, sizeof(tbuf), tok_cpy(a, to, sizeof(to), NULL) ? to : a, &chan);
            add_stat("[Joined %s]", chan);
        }
        return 0;
    }
    if (c[0] == 'l' && (!c[1] || c[1] == ' ')) {
        const char *a = sp_skip(c + 1), *pt = *a ? a : chan;
        if (*pt) { char wr[256]; snprintf(wr, sizeof(wr), "PART %s", pt); send_raw(s, wr); add_stat("[Left %s]", pt); }
        return 0;
    }
    if (!strncmp(c, "m ", 2)) {
        const char *p = sp_skip(c + 2); char d[128]; size_t dl = 0;
        if (tok_cpy(p, d, sizeof(d), &dl)) { const char *txt = sp_skip(p + dl); if (*txt) send_pm(s, d, txt, 1); }
        return 0;
    }
    if (!strncmp(c, "s ", 2)) {
        const char *a = sp_skip(c + 2);
        if (*a) { set_str(tbuf, sizeof(tbuf), a, &chan); add_stat("[Active target: %s]", chan); }
        return 0;
    }
    if (!strcmp(c, "q") || !strncmp(c, "q ", 2)) {
        const char *r = c[1] == ' ' ? sp_skip(c + 2) : "Leaving";
        char wr[320]; snprintf(wr, sizeof(wr), "QUIT :%s", *r ? r : "Leaving");
        send_raw(s, wr); flush_q(s);
        PostMessageA(g_hwnd, WM_CLOSE, 0, 0);
        return 1;
    }
    send_raw(s, c);
    char ts[32], ro[1100]; fmt_ts(ts, sizeof(ts));
    snprintf(ro, sizeof(ro), "<-- %s %s", ts, c);
    add_line(P_SELF, ro);
    return 0;
}

/* Async Winsock connect */
static void start_connect(HWND hwnd) {
    struct addrinfo hints = {0}, *res = NULL;
    hints.ai_family = AF_INET;
    hints.ai_socktype = SOCK_STREAM;
    if (getaddrinfo(srv, prt, &hints, &res) || !res) {
        add_stat("[DNS lookup failed for %s:%s]", srv, prt);
        return;
    }
    g_sock = socket(res->ai_family, res->ai_socktype, res->ai_protocol);
    if (g_sock == INVALID_SOCKET) {
        freeaddrinfo(res);
        add_stat("[socket() failed]");
        return;
    }
    WSAAsyncSelect(g_sock, hwnd, WM_IRC_SOCK, FD_CONNECT | FD_READ | FD_WRITE | FD_CLOSE);
    if (connect(g_sock, res->ai_addr, (int)res->ai_addrlen) == SOCKET_ERROR) {
        int err = WSAGetLastError();
        if (err != WSAEWOULDBLOCK) {
            add_stat("[connect() failed: %d]", err);
            closesocket(g_sock);
            g_sock = INVALID_SOCKET;
        }
    }
    freeaddrinfo(res);
    add_stat("Connecting to %s:%s as %s...", srv, prt, nick);
}

/* Subclassed input EDIT control */
static LRESULT CALLBACK InputProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp) {
    if (msg == WM_KEYDOWN) {
        char ibuf[IN_SZ] = {0};
        int ilen = GetWindowTextA(hwnd, ibuf, sizeof(ibuf));
        DWORD s0 = 0, s1 = 0;
        SendMessageA(hwnd, EM_GETSEL, (WPARAM)&s0, (LPARAM)&s1);
        int icur = (int)s1;

        if (wp == 'C' && (GetKeyState(VK_CONTROL) & 0x8000)) {
            if (s0 == s1 && g_sel_active && copy_selected_chat(g_hwnd)) return 0;
        }
        if (wp == VK_RETURN) {
            if (ilen > 0) {
                soff = 0;
                if (!g_ih.cnt || strcmp(g_ih.e[(g_ih.start + g_ih.cnt - 1) % IH_MAX], ibuf)) {
                    int idx = g_ih.cnt < IH_MAX
                        ? (g_ih.start + g_ih.cnt++) % IH_MAX
                        : (g_ih.start = (g_ih.start + 1) % IH_MAX, (g_ih.start + IH_MAX - 1) % IH_MAX);
                    snprintf(g_ih.e[idx], IN_SZ, "%s", ibuf);
                }
                g_ih.pos = -1;
                const char *cmd = ibuf[0] == ':' ? ibuf + 1 : NULL;
                while (cmd && (*cmd == ' ' || *cmd == '\t')) cmd++;
                if (cmd) {
                    if (*cmd) on_cmd(g_sock, cmd);
                    else InvalidateRect(g_hwnd, NULL, FALSE);
                } else if (*chan) {
                    send_pm(g_sock, chan, ibuf, 0);
                } else {
                    add_stat("[No active target; use :j #channel or :s target]");
                }
                SetWindowTextA(hwnd, "");
            }
            return 0;
        }
        if (wp == VK_UP || wp == VK_DOWN) {
            if (step_hist(&g_ih, wp == VK_UP ? 1 : -1, ibuf, &ilen, &icur)) {
                SetWindowTextA(hwnd, ibuf);
                SendMessageA(hwnd, EM_SETSEL, (WPARAM)icur, (LPARAM)icur);
            }
            return 0;
        }
        if (wp == VK_BACK && (GetKeyState(VK_CONTROL) & 0x8000)) {
            if (icur > 0) {
                int st = word_left(ibuf, icur);
                memmove(ibuf + st, ibuf + icur, (size_t)(ilen - icur + 1));
                SetWindowTextA(hwnd, ibuf);
                SendMessageA(hwnd, EM_SETSEL, (WPARAM)st, (LPARAM)st);
                g_ih.pos = -1;
            }
            return 0;
        }
        if (wp == VK_PRIOR || wp == VK_NEXT) {
            SendMessageA(g_hwnd, WM_KEYDOWN, wp, lp);
            return 0;
        }
    }
    return CallWindowProcA(g_orig_input_proc, hwnd, msg, wp, lp);
}

/* Main window procedure */
static LRESULT CALLBACK WndProc(HWND hwnd, UINT msg, WPARAM wp, LPARAM lp) {
    switch (msg) {
    case WM_CREATE: {
        g_hwnd = hwnd;
        g_font = CreateFontA(-15, 0, 0, 0, FW_NORMAL, FALSE, FALSE, FALSE,
            DEFAULT_CHARSET, OUT_DEFAULT_PRECIS, CLIP_DEFAULT_PRECIS,
            CLEARTYPE_QUALITY, FIXED_PITCH | FF_MODERN, "Consolas");
        if (!g_font) g_font = (HFONT)GetStockObject(ANSI_FIXED_FONT);
        g_br_chat   = CreateSolidBrush(g_bg_chat);
        g_br_in     = CreateSolidBrush(g_bg_in);
        g_br_scroll = CreateSolidBrush(g_bg_scroll);
        g_br_sel    = CreateSolidBrush(g_bg_sel);
        g_br_thumb  = CreateSolidBrush(RGB(0x46, 0x50, 0x61));
        apply_dark_titlebar(hwnd);

        g_input = CreateWindowExA(0, "EDIT", "",
            WS_CHILD | WS_VISIBLE | ES_AUTOHSCROLL,
            0, 0, 100, g_in_h, hwnd, (HMENU)IDC_INPUT,
            ((LPCREATESTRUCT)lp)->hInstance, NULL);
        SendMessageA(g_input, WM_SETFONT, (WPARAM)g_font, TRUE);
        SendMessageA(g_input, EM_LIMITTEXT, IN_SZ - 1, 0);
        g_orig_input_proc = (WNDPROC)SetWindowLongPtrA(g_input, GWLP_WNDPROC, (LONG_PTR)InputProc);

        rebuild_wrap(hwnd);
        start_connect(hwnd);
        return 0;
    }
    case WM_SIZE: {
        int w = LOWORD(lp), h = HIWORD(lp);
        int ch = h - g_in_h; if (ch < 0) ch = 0;
        MoveWindow(g_input, 0, ch, w, g_in_h, TRUE);
        rebuild_wrap(hwnd);
        InvalidateRect(hwnd, NULL, FALSE);
        return 0;
    }
    case WM_SETFOCUS:
        if (g_input) SetFocus(g_input);
        return 0;
    case WM_SETCURSOR:
        if ((HWND)wp == hwnd && LOWORD(lp) == HTCLIENT) {
            POINT pt; GetCursorPos(&pt); ScreenToClient(hwnd, &pt);
            RECT rc; GetClientRect(hwnd, &rc);
            if (pt.y < chat_height_px(hwnd) && pt.x < rc.right - SB_WIDTH) {
                SetCursor(LoadCursorA(NULL, IDC_IBEAM));
                return TRUE;
            }
        }
        break;
    case WM_CTLCOLOREDIT:
        if ((HWND)lp == g_input) {
            HDC hdc = (HDC)wp;
            SetTextColor(hdc, RGB(0xE6, 0xF5, 0xFF));
            SetBkColor(hdc, g_bg_in);
            return (LRESULT)g_br_in;
        }
        break;
    case WM_CTLCOLORSCROLLBAR:
        return (LRESULT)g_br_scroll;
    case WM_KEYDOWN: {
        if ((wp == 'C' || wp == VK_INSERT) && (GetKeyState(VK_CONTROL) & 0x8000)) {
            if (copy_selected_chat(hwnd)) return 0;
        }
        if (wp == 'A' && (GetKeyState(VK_CONTROL) & 0x8000) && wcnt > 0) {
            g_sel_active = 1;
            g_sel_anchor_line = 0; g_sel_anchor_col = 0;
            g_sel_end_line = wcnt - 1; g_sel_end_col = (int)strlen(wbuf[wcnt - 1].t);
            InvalidateRect(hwnd, NULL, FALSE);
            return 0;
        }
        int st = vis_rows(hwnd) - 1;
        if (wp == VK_PRIOR) soff += st > 0 ? st : 1;
        else if (wp == VK_NEXT) soff -= st > 0 ? st : 1;
        else break;
        if (soff < 0) soff = 0;
        if (soff > max_soff(hwnd)) soff = max_soff(hwnd);
        update_scrollbar(hwnd);
        InvalidateRect(hwnd, NULL, FALSE);
        return 0;
    }
    case WM_MOUSEWHEEL: {
        int delta = GET_WHEEL_DELTA_WPARAM(wp) / WHEEL_DELTA;
        soff += delta * 3;
        if (soff < 0) soff = 0;
        if (soff > max_soff(hwnd)) soff = max_soff(hwnd);
        update_scrollbar(hwnd);
        InvalidateRect(hwnd, NULL, FALSE);
        return 0;
    }
    case WM_LBUTTONDOWN: {
        POINT pt = { (short)LOWORD(lp), (short)HIWORD(lp) };
        RECT track, thumb;
        get_sb_thumb(hwnd, &track, &thumb);
        if (PtInRect(&track, pt) && !IsRectEmpty(&thumb)) {
            if (PtInRect(&thumb, pt)) {
                g_sb_drag = 1;
                g_sb_drag_off = pt.y - thumb.top;
                SetCapture(hwnd);
            } else {
                int max_s = max_soff(hwnd);
                int th = thumb.bottom - thumb.top;
                int range_px = chat_height_px(hwnd) - th;
                int y = pt.y - th / 2;
                if (y < 0) y = 0;
                if (y > range_px) y = range_px;
                soff = range_px > 0 ? max_s - (int)((long long)y * max_s / range_px) : 0;
                InvalidateRect(hwnd, NULL, FALSE);
            }
            return 0;
        }
        if (pt.y < chat_height_px(hwnd) && wcnt > 0) {
            int line_idx = 0, col = 0;
            hit_test_chat(hwnd, pt, &line_idx, &col);
            g_sel_dragging = 1;
            g_sel_active = 1;
            g_sel_anchor_line = g_sel_end_line = line_idx;
            g_sel_anchor_col = g_sel_end_col = col;
            SetCapture(hwnd);
            InvalidateRect(hwnd, NULL, FALSE);
            return 0;
        }
        break;
    }
    case WM_LBUTTONDBLCLK: {
        POINT pt = { (short)LOWORD(lp), (short)HIWORD(lp) };
        if (pt.y < chat_height_px(hwnd) && wcnt > 0) {
            int line_idx = 0, col = 0;
            hit_test_chat(hwnd, pt, &line_idx, &col);
            const char *t = wbuf[line_idx].t;
            int len = (int)strlen(t);
            int s = col, e = col;
            while (s > 0 && is_word_ch((unsigned char)t[s - 1])) s--;
            while (e < len && is_word_ch((unsigned char)t[e])) e++;
            g_sel_active = (e > s);
            g_sel_anchor_line = g_sel_end_line = line_idx;
            g_sel_anchor_col = s;
            g_sel_end_col = e;
            InvalidateRect(hwnd, NULL, FALSE);
            return 0;
        }
        break;
    }
    case WM_MOUSEMOVE:
        if (g_sb_drag) {
            int max_s = max_soff(hwnd);
            RECT track, thumb;
            get_sb_thumb(hwnd, &track, &thumb);
            int th = thumb.bottom - thumb.top;
            int range_px = chat_height_px(hwnd) - th;
            int y = (short)HIWORD(lp) - g_sb_drag_off;
            if (y < 0) y = 0;
            if (y > range_px) y = range_px;
            soff = range_px > 0 ? max_s - (int)((long long)y * max_s / range_px) : 0;
            InvalidateRect(hwnd, NULL, FALSE);
            return 0;
        }
        if (g_sel_dragging) {
            POINT pt = { (short)LOWORD(lp), (short)HIWORD(lp) };
            int line_idx = 0, col = 0;
            hit_test_chat(hwnd, pt, &line_idx, &col);
            g_sel_end_line = line_idx;
            g_sel_end_col = col;
            g_sel_active = !(g_sel_anchor_line == g_sel_end_line && g_sel_anchor_col == g_sel_end_col);
            InvalidateRect(hwnd, NULL, FALSE);
            return 0;
        }
        break;
    case WM_LBUTTONUP:
        if (g_sb_drag) {
            g_sb_drag = 0;
            ReleaseCapture();
            return 0;
        }
        if (g_sel_dragging) {
            g_sel_dragging = 0;
            ReleaseCapture();
            return 0;
        }
        break;
    case WM_RBUTTONUP: {
        POINT pt = { (short)LOWORD(lp), (short)HIWORD(lp) };
        if (pt.y < chat_height_px(hwnd)) {
            HMENU menu = CreatePopupMenu();
            AppendMenuA(menu, MF_STRING | (g_sel_active ? MF_ENABLED : MF_GRAYED), IDM_COPY, "Copy\tCtrl+C");
            AppendMenuA(menu, MF_STRING | (wcnt > 0 ? MF_ENABLED : MF_GRAYED), IDM_COPY_ALL, "Copy All");
            AppendMenuA(menu, MF_SEPARATOR, 0, NULL);
            AppendMenuA(menu, MF_STRING, IDM_CLEAR, "Clear Chat");

            POINT scr = pt;
            ClientToScreen(hwnd, &scr);
            int cmd = TrackPopupMenu(menu, TPM_RETURNCMD | TPM_RIGHTBUTTON, scr.x, scr.y, 0, hwnd, NULL);
            DestroyMenu(menu);

            if (cmd == IDM_COPY) copy_selected_chat(hwnd);
            else if (cmd == IDM_COPY_ALL) copy_all_chat(hwnd);
            else if (cmd == IDM_CLEAR) clear_chat();
            return 0;
        }
        break;
    }
    case WM_ERASEBKGND:
        return 1;
    case WM_PAINT: {
        PAINTSTRUCT ps;
        HDC hdc = BeginPaint(hwnd, &ps);
        RECT rc; GetClientRect(hwnd, &rc);
        int ch = chat_height_px(hwnd);
        int cw = rc.right - rc.left;
        if (cw < 1) cw = 1;
        if (ch < 1) ch = 1;

        HDC memdc = CreateCompatibleDC(hdc);
        HBITMAP membmp = CreateCompatibleBitmap(hdc, cw, ch);
        HBITMAP oldbmp = (HBITMAP)SelectObject(memdc, membmp);

        RECT rchat = {0, 0, cw, ch};
        FillRect(memdc, &rchat, g_br_chat);

        HFONT old = (HFONT)SelectObject(memdc, g_font);
        SetBkMode(memdc, TRANSPARENT);

        int vr = vis_rows(hwnd);
        int end_i = wcnt - soff; if (end_i < 0) end_i = 0;
        int start_i = end_i - vr; if (start_i < 0) start_i = 0;

        int sel_l0 = -1, sel_c0 = 0, sel_l1 = -1, sel_c1 = 0;
        if (g_sel_active) get_norm_selection(&sel_l0, &sel_c0, &sel_l1, &sel_c1);

        for (int i = start_i, r = 0; i < end_i && r < vr; i++, r++) {
            COLORREF fg = RGB(0xE0, 0xE4, 0xEA);
            if (wbuf[i].p == P_SELF) fg = RGB(0x66, 0xE0, 0x8A);
            else if (wbuf[i].p == P_STAT) fg = RGB(0xF0, 0xC6, 0x54);
            SetTextColor(memdc, fg);

            int y0 = r * g_line_h + 2;
            int y1 = (r + 1) * g_line_h + 2;
            RECT lr = {8, y0, cw - SB_WIDTH - 8, y1};
            DrawTextA(memdc, wbuf[i].t, -1, &lr, DT_SINGLELINE | DT_NOPREFIX);

            if (g_sel_active && i >= sel_l0 && i <= sel_l1) {
                int len = (int)strlen(wbuf[i].t);
                int sc = (i == sel_l0) ? sel_c0 : 0;
                int ec = (i == sel_l1) ? sel_c1 : len;
                if (sc < 0) sc = 0;
                if (ec > len) ec = len;
                if (ec > sc) {
                    SIZE sz_s = {0}, sz_e = {0};
                    GetTextExtentPoint32A(memdc, wbuf[i].t, sc, &sz_s);
                    GetTextExtentPoint32A(memdc, wbuf[i].t, ec, &sz_e);
                    RECT sr = {8 + sz_s.cx, y0, 8 + sz_e.cx, y1};
                    FillRect(memdc, &sr, g_br_sel);
                    SetTextColor(memdc, RGB(0xFF, 0xFF, 0xFF));
                    DrawTextA(memdc, wbuf[i].t + sc, ec - sc, &sr, DT_SINGLELINE | DT_NOPREFIX);
                }
            }
        }

        if (soff > 0) {
            static HBRUSH s_br_banner = NULL;
            if (!s_br_banner) s_br_banner = CreateSolidBrush(RGB(0x25, 0x2B, 0x35));
            char b[128];
            snprintf(b, sizeof(b), "[Scrolled up %d | PgUp/PgDn or Wheel]", soff);
            RECT sb = {0, ch - g_line_h, cw - SB_WIDTH, ch};
            FillRect(memdc, &sb, s_br_banner);
            SetTextColor(memdc, RGB(0xF0, 0xC6, 0x54));
            sb.left += 8;
            DrawTextA(memdc, b, -1, &sb, DT_SINGLELINE | DT_NOPREFIX);
        }

        RECT track, thumb;
        get_sb_thumb(hwnd, &track, &thumb);
        FillRect(memdc, &track, g_br_scroll);
        if (!IsRectEmpty(&thumb)) {
            FillRect(memdc, &thumb, g_br_thumb);
        }

        SelectObject(memdc, old);
        BitBlt(hdc, 0, 0, cw, ch, memdc, 0, 0, SRCCOPY);
        SelectObject(memdc, oldbmp);
        DeleteObject(membmp);
        DeleteDC(memdc);

        EndPaint(hwnd, &ps);
        return 0;
    }
    case WM_IRC_SOCK: {
        SOCKET s = (SOCKET)wp;
        int ev = WSAGETSELECTEVENT(lp);
        int err = WSAGETSELECTERROR(lp);
        if (s != g_sock) return 0;

        if (ev & FD_CONNECT) {
            if (err) {
                add_stat("[Connect failed: %d]", err);
                closesocket(g_sock); g_sock = INVALID_SOCKET;
                return 0;
            }
            g_sock_connected = 1;
            add_stat("Connected to %s:%s as %s", srv, prt, nick);
            char reg[1024];
            int rp = (pass && *pass) ? snprintf(reg, sizeof(reg), "PASS %s\r\n", pass) : 0;
            rp += snprintf(reg + rp, sizeof(reg) - (size_t)rp,
                "NICK %s\r\nUSER %s 0 * :BIC IRC Client\r\n", nick, nick);
            if (*chan) {
                rp += snprintf(reg + rp, sizeof(reg) - (size_t)rp, "JOIN %s\r\n", chan);
            }
            enq_send(g_sock, reg, rp);
        }
        if (ev & FD_WRITE) {
            if (flush_q(g_sock) < 0) {
                closesocket(g_sock); g_sock = INVALID_SOCKET;
            }
        }
        if (ev & FD_READ) {
            int b = recv(g_sock, g_rbuf, sizeof(g_rbuf) - 1, 0);
            if (b > 0) {
                for (int i = 0; i < b; i++) {
                    if (g_rbuf[i] == '\n') {
                        if (g_llen && g_lbuf[g_llen - 1] == '\r') g_llen--;
                        g_lbuf[g_llen] = '\0';
                        handle_irc(g_sock, g_lbuf);
                        g_llen = 0;
                    } else {
                        if (g_llen >= IRC_LINE) {
                            g_lbuf[g_llen] = '\0';
                            handle_irc(g_sock, g_lbuf);
                            g_llen = 0;
                        }
                        g_lbuf[g_llen++] = g_rbuf[i];
                    }
                }
            }
        }
        if (ev & FD_CLOSE) {
            g_sock_connected = 0;
            add_stat("[Disconnected from server]");
            closesocket(g_sock);
            g_sock = INVALID_SOCKET;
        }
        return 0;
    }
    case WM_DESTROY:
        if (g_sock != INVALID_SOCKET) {
            if (g_sock_connected) {
                send_raw(g_sock, "QUIT :Leaving");
                flush_q(g_sock);
            }
            closesocket(g_sock);
            g_sock = INVALID_SOCKET;
        }
        if (g_font && g_font != GetStockObject(ANSI_FIXED_FONT)) DeleteObject(g_font);
        if (g_br_chat) DeleteObject(g_br_chat);
        if (g_br_in) DeleteObject(g_br_in);
        if (g_br_scroll) DeleteObject(g_br_scroll);
        if (g_br_sel) DeleteObject(g_br_sel);
        if (g_br_thumb) DeleteObject(g_br_thumb);
        PostQuitMessage(0);
        return 0;
    }
    return DefWindowProcA(hwnd, msg, wp, lp);
}

static void show_usage_and_exit(const char *err) {
    char msg[512];
    if (err && *err) {
        snprintf(msg, sizeof(msg),
            "%s\n\nUsage: bic.exe [-h host] [-p port] [-n nick] [-c #channel] [-k pass] [-v]",
            err);
    } else {
        snprintf(msg, sizeof(msg),
            "Usage: bic.exe [-h host] [-p port] [-n nick] [-c #channel] [-k pass] [-v]");
    }
    MessageBoxA(NULL, msg, "BIC IRC Client", MB_OK | MB_ICONINFORMATION);
    ExitProcess(err && *err ? 1 : 0);
}

static char *dup_w2u8(const wchar_t *ws) {
    if (!ws) return NULL;
    int len = WideCharToMultiByte(CP_UTF8, 0, ws, -1, NULL, 0, NULL, NULL);
    if (len <= 0) return NULL;
    char *out = (char *)malloc((size_t)len);
    if (!out) return NULL;
    WideCharToMultiByte(CP_UTF8, 0, ws, -1, out, len, NULL, NULL);
    return out;
}

static void parse_cli_args(void) {
    int argc = 0;
    LPWSTR *wargv = CommandLineToArgvW(GetCommandLineW(), &argc);
    if (!wargv) return;

    for (int i = 1; i < argc; i++) {
        char *arg = dup_w2u8(wargv[i]);
        if (!arg) continue;
        if (!strcmp(arg, "-h") || !strcmp(arg, "-p") || !strcmp(arg, "-n") ||
            !strcmp(arg, "-c") || !strcmp(arg, "-k")) {
            if (i + 1 >= argc) {
                char err[128];
                snprintf(err, sizeof(err), "Missing value for option %s", arg);
                free(arg);
                LocalFree(wargv);
                show_usage_and_exit(err);
            }
            char *val = dup_w2u8(wargv[++i]);
            if (!strcmp(arg, "-h")) srv = val;
            else if (!strcmp(arg, "-p")) prt = val;
            else if (!strcmp(arg, "-n")) { set_str(nbuf, sizeof(nbuf), val, &nick); free(val); }
            else if (!strcmp(arg, "-c")) { set_str(tbuf, sizeof(tbuf), val, &chan); free(val); }
            else if (!strcmp(arg, "-k")) pass = val;
            free(arg);
        } else if (!strcmp(arg, "-v")) {
            free(arg);
            LocalFree(wargv);
            MessageBoxA(NULL, "bic " BIC_VERSION, "BIC IRC Client", MB_OK | MB_ICONINFORMATION);
            ExitProcess(0);
        } else if (!strcmp(arg, "--help") || !strcmp(arg, "-?")) {
            free(arg);
            LocalFree(wargv);
            show_usage_and_exit(NULL);
        } else {
            char err[160];
            snprintf(err, sizeof(err), "Unknown argument: %s", arg);
            free(arg);
            LocalFree(wargv);
            show_usage_and_exit(err);
        }
    }
    LocalFree(wargv);
}

int WINAPI WinMain(HINSTANCE hInst, HINSTANCE hPrev, LPSTR lpCmd, int nCmdShow) {
    (void)hPrev; (void)lpCmd;
    srand((unsigned)time(NULL));
    snprintf(nbuf, sizeof(nbuf), "bic-user-%04X", (unsigned)(rand() & 0xFFFF));
    parse_cli_args();

    WSADATA wsa;
    if (WSAStartup(MAKEWORD(2, 2), &wsa)) return 1;

    WNDCLASSEXA wc = {0};
    wc.cbSize = sizeof(wc);
    wc.lpfnWndProc = WndProc;
    wc.hInstance = hInst;
    wc.hCursor = LoadCursor(NULL, IDC_ARROW);
    wc.style = CS_DBLCLKS;
    wc.lpszClassName = "BicWin32Class";
    RegisterClassExA(&wc);

    char title[256];
    snprintf(title, sizeof(title), "BIC IRC Client");

    HWND hwnd = CreateWindowExA(0, wc.lpszClassName, title,
        WS_OVERLAPPEDWINDOW | WS_CLIPCHILDREN,
        CW_USEDEFAULT, CW_USEDEFAULT, 920, 600,
        NULL, NULL, hInst, NULL);
    if (!hwnd) { WSACleanup(); return 1; }

    ShowWindow(hwnd, nCmdShow);
    UpdateWindow(hwnd);

    MSG m;
    while (GetMessageA(&m, NULL, 0, 0) > 0) {
        TranslateMessage(&m);
        DispatchMessageA(&m);
    }

    WSACleanup();
    return (int)m.wParam;
}
