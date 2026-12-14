# OrthoLoq

A satisfiability solver for Birkhoff–von Neumann quantum logic, with support for model generation.

OrthoLoq decides **weak satisfiability** of Birkhoff–von Neumann formulae over a specified finite-dimensional complex Hilbert space. It combines lattice- and dimension-based reasoning with an exact algebraic backend. For supported satisfiable instances, it can also output a concrete model in the form of orthogonal projectors.

## Requirements

- A C++20 compiler (`clang++` by default)
- `make`
- Boost headers (Boost.Multiprecision and Boost.Rational)
- The Z3 runtime library (`libz3`) for exact solving

On Ubuntu, you can install these dependencies with:

```bash
sudo apt update
sudo apt install clang make build-essential libboost-dev libz3-4
```

Z3 is loaded dynamically at runtime, so its development headers are not required to compile OrthoLoq. If Z3 is unavailable, some instances cannot be decided by the complete solver.

## Build

Run the following command from the project directory (the directory containing `Makefile`):

```bash
make
```

This creates the executable `ortholoq`. To remove the executable and object files, run:

```bash
make clean
```

## Run

Pass a `.qlcir` input file to the executable:

```bash
./ortholoq benchmarks/original84/physics/interference_2path_d2.qlcir
```

For this example, the solver returns:

```text
SAT
```

To request a model, add `--model`:

```bash
./ortholoq --model benchmarks/original84/physics/interference_2path_d2.qlcir
```

One verified output for this benchmark is:

```text
SAT
model dimension: 2
path1 projector:
  [ 1/2 -1/2]
  [-1/2  1/2]
psi projector:
  [1/2 1/2]
  [1/2 1/2]
path0 projector:
  [1/5 2/5]
  [2/5 4/5]
output projector:
  [1/2 1/2]
  [1/2 1/2]
```

The exact matrices may differ between valid models. Model generation currently supports selected constructive witnesses; OrthoLoq can establish `SAT` even when a concrete model cannot be printed.

For solver statistics, use:

```bash
./ortholoq --stats benchmarks/original84/physics/interference_2path_d2.qlcir
```

Other options include `--fast-only` (abstract reasoning only; may return `UNKNOWN`) and `--exact-only` (direct exact solving). Their syntax is:

```text
ortholoq [--model] [--stats] [--fast-only|--exact-only] <file.qlcir>
```

## Input format (QLCIR-G1)

A `.qlcir` file describes one formula and the dimension of its Hilbert space.
The format represents the formula as a directed acyclic graph of gates.

- `#QLCIR-G1` is the required format header. Other lines starting with `#` are comments; empty lines are ignored.
- `dim(d)` specifies the positive integer dimension `d`.
- `output(r)` selects the root of the formula. The reference `r` may be a variable name or a gate identifier.
- A gate is defined as `id = and(a, b, ...)`, `id = or(a, b, ...)`, or `id = not(a)`. Gate identifiers are unique positive integers. The operations `and` and `or` require at least two arguments, and `not` requires exactly one.
- Each argument is either a variable name (letters, digits and underscores, beginning with a letter or underscore) or the identifier of an earlier gate. Variables do not need a separate declaration. The names `dim`, `output`, `and`, `or`, and `not` are reserved. Nested operation calls are written as separate gates.

For example, the following file encodes `(p ∧ (q ∨ r)) ∧ ¬((p ∧ q) ∨ (p ∧ r))` in dimension two:

```text
#QLCIR-G1
dim(2)
output(6)
1 = or(q, r)
2 = and(p, q)
3 = and(p, r)
4 = or(2, 3)
5 = not(4)
6 = and(p, 1, 5)
```

Save it as `example.qlcir` and run `./ortholoq example.qlcir`. The expected result is `SAT`. Changing the dimension to one gives `UNSAT`.

The operations denote intersection, subspace sum, and orthogonal complement, respectively. The solver checks whether the output can denote a nonzero subspace. The bottom and top elements can be expressed using `and(p, n)` and `or(p, n)`, respectively, where `n` is a gate defined by `not(p)` (and referenced by its numeric identifier).

## Benchmarks

The `benchmarks/` directory contains **133 instances**: 84 original instances in `original84/` and 49 scaling instances in `scaling49/`. The inputs use the QLCIR-G1 format and retain their `.qlcir` extension.

## Notes

The provided `Makefile` targets Linux-like environments and links against `libdl` for dynamic library loading. The solver's source code is C++20; the benchmark inputs are separate from the compiled executable.

## License

OrthoLoq is licensed under the MIT License. See [LICENSE](LICENSE) for details.

Third-party dependencies are distributed separately under their own licenses:

- [Z3](https://github.com/Z3Prover/z3) — MIT License.
- [Boost](https://www.boost.org/) (Multiprecision and Rational) — Boost Software License 1.0.
