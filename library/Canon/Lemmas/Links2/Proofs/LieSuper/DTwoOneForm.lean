/-
The invariant form of the Lie superalgebras `D(2,1;α)`.
-/
import Canon.Lemmas.LieSuper.DTwoOneForm
import Canon.Published2.LieSuper.DTwoOneForm

/-!
# The invariant form of `D(2,1;α)`

The proofs have an invariant form of the Lie superalgebra with three parameters over every
commutative ring.  Over a field, when no parameter is zero, it is the official form times the
product of the parameters.

## Main results

* `Published2.Links.LieSuper.dTwoOneAmbientForm_eq`: the forms on all triples of matrices.
* `Published2.Links.LieSuper.dTwoOneForm_eq`: the forms on the triples of traceless matrices.
-/

open LieSuperalgebraB

namespace Published2.Links.LieSuper

variable {K : Type*} [Field K] {σ₁ σ₂ σ₃ : K}

/-- Over a field, and for nonzero parameters, the form of the proofs on triples of matrices and
tensors is the product of the parameters times the official form. -/
theorem dTwoOneAmbientForm_eq (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0) (h₃ : σ₃ ≠ 0) :
    dTwoOneAmbientForm σ₁ σ₂ σ₃ =
      (σ₁ * σ₂ * σ₃) • Published2.LieSuper.dTwoOneForm σ₁ σ₂ σ₃ := by
  refine LinearMap.ext₂ fun X Y => ?_
  change _ = σ₁ * σ₂ * σ₃ * ((X.1.1 * Y.1.1).trace / σ₁ + (X.1.2.1 * Y.1.2.1).trace / σ₂ +
      (X.1.2.2 * Y.1.2.2).trace / σ₃ -
      2 * ∑ i, ∑ i', symplecticTwo K i i' * contractFirst X.2 Y.2 i i')
  have h : ∑ i, ∑ i', symplecticTwo K i i' * contractFirst X.2 Y.2 i i' =
      tensorPairing X.2 Y.2 := by
    simp [Fin.sum_univ_two, symplecticTwo, contractFirst_apply, tensorPairing]
    ring
  rw [h, dTwoOneAmbientForm_apply]
  field_simp

/-- Over a field, and for nonzero parameters, the invariant form of the proofs is the product of the
parameters times the official form. -/
theorem dTwoOneForm_eq (h₁ : σ₁ ≠ 0) (h₂ : σ₂ ≠ 0) (h₃ : σ₃ ≠ 0) :
    LieSuperalgebraB.dTwoOneForm σ₁ σ₂ σ₃ = (σ₁ * σ₂ * σ₃) •
      (Published2.LieSuper.dTwoOneForm σ₁ σ₂ σ₃).restrict (dTwoOneSubmodule K) := by
  rw [LieSuperalgebraB.dTwoOneForm, dTwoOneAmbientForm_eq h₁ h₂ h₃]
  rfl

end Published2.Links.LieSuper
