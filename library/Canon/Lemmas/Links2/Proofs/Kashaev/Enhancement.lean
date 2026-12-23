/-
The matrix that closes a strand in Kashaev's invariant: the matrix of the proofs and the official
ones.
-/
import Canon.Kashaev.EnhancedOperator
import Canon.Other.Proofs.KnotPolynomial.KashaevInvariant
import Canon.Topology.Knot.ColoredJones.Kashaev

/-!
# The matrix that closes a strand in Kashaev's invariant

For every `N` the matrix `Canon.Kashaev.muMatrix N` of the proofs, `-exp (π i / N)` times the cyclic
shift of `N` basis vectors, is the official matrix `ColoredJones.kashaevEnhancementMatrix N` of the
enhanced Yang–Baxter operator, and the matrix `Kashaev.mu N` of the official invariant.

## Main statements

* `Published2.Links.Kashaev.muMatrix_eq_kashaevEnhancementMatrix`
* `Published2.Links.Kashaev.muMatrix_eq_mu`
* `Published2.Links.Kashaev.muMatrix_eq_toMatrix`
-/

open YangBaxter

namespace Published2.Links.Kashaev

/-- The matrix that closes a strand in the proofs is the matrix of the official enhanced Yang–Baxter
operator of Kashaev. -/
theorem muMatrix_eq_kashaevEnhancementMatrix (N : ℕ) :
    Canon.Kashaev.muMatrix N = ColoredJones.kashaevEnhancementMatrix N := by
  have h : Canon.Kashaev.root N = ColoredJones.halfRoot N := by
    change Complex.exp (Real.pi * Complex.I / N) = Complex.exp (1 * Real.pi * Complex.I / N)
    rw [one_mul]
  rw [Canon.Kashaev.muMatrix, ColoredJones.kashaevEnhancementMatrix, h]

/-- The matrix that closes a strand in the proofs is the one that closes a strand in the official
invariant of Kashaev. -/
theorem muMatrix_eq_mu (N : ℕ) : Canon.Kashaev.muMatrix N = _root_.Kashaev.mu N :=
  rfl

/-- The matrix that closes a strand in the proofs is that of the map `μ` of every enhanced
Yang–Baxter operator which is officially Kashaev's operator in some basis. -/
theorem muMatrix_eq_toMatrix {N : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {e : Module.Basis (Fin N) ℂ V} {S : EnhancedYangBaxterOperator V}
    (h : S.IsKashaev e) : Canon.Kashaev.muMatrix N = LinearMap.toMatrix e e S.μ.toLinearMap :=
  h.2.1.symm

end Published2.Links.Kashaev
