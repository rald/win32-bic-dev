.PHONY: all clean

CC = gcc
SRCS = bic.c
CFLAGS = -Wall -Wextra -Os
LDFLAGS = -mwindows -static -lws2_32 -lgdi32 -luser32 -s

all: bic.exe

bic.exe: $(SRCS)
	$(CC) $(CFLAGS) $(SRCS) -o bic.exe $(LDFLAGS)

clean:
	rm -f bic.exe

