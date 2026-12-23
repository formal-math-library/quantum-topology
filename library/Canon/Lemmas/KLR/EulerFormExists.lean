/-
The Euler form of the Grothendieck group of Webster's tensor product algebra.
-/
import Canon.KLR.ParameterPolynomials
import Canon.Lemmas.KLR.TensorProductEuler
import Canon.Lemmas.KLR.TensorProductFinite

/-!
# Webster's tensor product algebras have one Euler form

## Main results

* `KLR.TensorProductAlgebra.K0.existsUnique_isEulerForm`: for parameter polynomials of a Cartan
  datum there is exactly one Euler form on `K₀(T^λ)`.
-/

universe u v

open scoped DirectSum

namespace KLR.TensorProductAlgebra.K0

/-- **The Euler form** `⟨[P], [P']⟩ = dim_q Hom(P, P')` of `K₀(T^λ)` exists and is unique, for
parameter polynomials of a Cartan datum. -/
theorem existsUnique_isEulerForm {I : Type u} [DecidableEq I] {C : QuantumGroup.CartanDatum I}
    {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
    [hQ : Fact (IsParameterPolynomials C Q)] {l : ℕ} (lam : Fin l → I → ℕ) :
    ∃! B, IsEulerForm C.pairing (fun i => (C.d i : ℤ)) Q lam B :=
  (exists_isEulerForm _ _ _ lam (finite_of_parameters hQ.out lam)).elim fun B hB =>
    ⟨B, hB, fun _ h => h.eq _ _ _ _ hB⟩

end KLR.TensorProductAlgebra.K0
