/-
One-forms in a module over a Clifford algebra.
-/
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# One-forms in a module over a Clifford algebra

Let `σ i` be skew operators on an inner product space with `σ i σ j + σ j σ i = -2 δ i j`.  For a
unit vector `b` the vectors `-σ i b` are orthonormal, so a one-form with the components `q i` is
the vector `∑ i, q i • -σ i b`.

## Main results

* `FurtherProofs.MonopoleKnot.inner_cliffordMap`: the vectors are orthonormal.
* `FurtherProofs.MonopoleKnot.sum_cliffordMap`: the operator of Dirac type on one-forms.
-/

open scoped RealInnerProductSpace

namespace FurtherProofs.MonopoleKnot

variable {ι : Type*} [DecidableEq ι] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {σ : ι → F →L[ℝ] F}

/-- The vectors `σ i b` are orthonormal. -/
theorem inner_cliffordMap (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p) {b : F}
    (hb : ‖b‖ = 1) (i j : ι) : ⟪σ i b, σ j b⟫ = if i = j then 1 else 0 := by
  have h := congrArg (fun q => ⟪b, q⟫) (hcl i j b)
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hb] at h
  have h1 := hskew i b (σ j b)
  have h2 := hskew j b (σ i b)
  have h3 := real_inner_comm (σ i b) (σ j b)
  split_ifs at h ⊢ <;> linarith

/-- The image under the operator of the vector of the components of a one-form. -/
theorem sum_cliffordMap [Fintype ι]
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p) (b : F)
    (q : ι → ι → ℝ) : ∑ i, σ i (∑ j, q i j • -σ j b) =
      (∑ i, q i i) • b - (2⁻¹ : ℝ) • ∑ i, ∑ j, (q i j - q j i) • σ i (σ j b) := by
  have h1 : ∑ i, ∑ j, q j i • σ i (σ j b) =
      -∑ i, ∑ j, q i j • σ i (σ j b) - (2 * ∑ i, q i i) • b := by
    rw [Finset.sum_comm]
    have h2 : ∀ i j, q i j • σ j (σ i b) = -(q i j • σ i (σ j b)) -
        (if i = j then 2 * q i j else 0) • b := fun i j => by
      rw [eq_sub_of_add_eq' (hcl i j b)]
      split_ifs <;> module
    simp only [h2, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true, ← Finset.mul_sum]
  simp only [sub_smul, Finset.sum_sub_distrib, h1, map_sum, map_smul, map_neg, smul_neg,
    Finset.sum_neg_distrib]
  module

end FurtherProofs.MonopoleKnot
