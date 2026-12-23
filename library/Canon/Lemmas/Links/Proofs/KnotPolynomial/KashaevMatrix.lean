import Canon.Kashaev.RMatrix
import Canon.Other.Proofs.KnotPolynomial.KashaevInvariant

/-!
# Kashaev's R-matrix in two versions

`Canon.Kashaev.rMatrix` and `Kashaev.rMatrix` are Kashaev's R-matrix in the form of Murakami and
Murakami. They are equal.

## Main results

* `Published.Links.Kashaev.rMatrix_eq`
-/

namespace Published.Links.Kashaev

/-- For every `N`, Kashaev's R-matrix `Canon.Kashaev.rMatrix N` and the matrix `Kashaev.rMatrix N`
are equal: for all indices `a`, `b`, `c`, `d` below `N` their entries in row `(c, d)` and column
`(a, b)` are the same number. -/
theorem rMatrix_eq (N : ℕ) : Canon.Kashaev.rMatrix N = _root_.Kashaev.rMatrix N :=
  rfl

end Published.Links.Kashaev
