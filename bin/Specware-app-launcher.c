/* Launcher for Specware.app: runs Contents/Resources/script with /bin/sh.
   Build as a universal binary:
     clang -arch arm64 -arch x86_64 -mmacosx-version-min=10.13 -O2 \
       -o Specware.app/Contents/MacOS/Specware Specware-app-launcher.c
   (run in bin/), then: codesign --force --deep -s - Specware.app */

#include <libgen.h>
#include <limits.h>
#include <mach-o/dyld.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

int main(int argc, char **argv) {
  char exe[PATH_MAX], real[PATH_MAX], res[PATH_MAX], script[PATH_MAX];
  uint32_t size = sizeof exe;

  if (_NSGetExecutablePath(exe, &size) != 0 || realpath(exe, real) == NULL) {
    fprintf(stderr, "Specware: cannot find own executable path\n");
    return 1;
  }
  /* real = .../Specware.app/Contents/MacOS/Specware */
  snprintf(res, sizeof res, "%s/../Resources", dirname(real));
  snprintf(script, sizeof script, "%s/script", res);
  if (chdir(res) != 0) {
    perror("Specware: chdir to Resources");
    return 1;
  }

  /* Pass on any arguments except the -psn_ one older macOS adds. */
  char **args = calloc((size_t)argc + 2, sizeof *args);
  int n = 0;
  args[n++] = "/bin/sh";
  args[n++] = script;
  for (int i = 1; i < argc; i++)
    if (strncmp(argv[i], "-psn_", 5) != 0)
      args[n++] = argv[i];
  args[n] = NULL;

  execv("/bin/sh", args);
  perror("Specware: exec /bin/sh");
  return 1;
}
