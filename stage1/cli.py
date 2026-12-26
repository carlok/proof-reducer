"""Route the build-free scan away from the options shared by report and trim."""
import sys


def main(argv=None):
    argv = list(sys.argv[1:] if argv is None else argv)
    if argv[:1] == ['scan']:
        from .source_scan import main as scan
        return scan(argv[1:])
    from .v01 import main as run
    return run(argv)


if __name__ == '__main__':
    raise SystemExit(main())
