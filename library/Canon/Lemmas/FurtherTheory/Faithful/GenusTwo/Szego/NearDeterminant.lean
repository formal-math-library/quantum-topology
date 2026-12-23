/-
The quotient of the determinants of two matrices that have poles.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.SmoothWithin
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Quotients of determinants

Near the theta divisor the values of the Szegő kernel have poles, but the inverse `D⁻¹` of one of
them is smooth, and so are certain combinations with the others.  The quotient of the determinants
of two values is then smooth: it is the determinant of a matrix of these combinations.

## Main results

* `FurtherTheory.Faithful.det_div_det_eq`: the quotient as a determinant;
* `FurtherTheory.Faithful.isSmoothWithin_det_div`: its smoothness.
-/

open Filter Topology
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A quotient of determinants as the determinant of a block matrix. -/
theorem det_div_det_eq (A B C D : Matrix n n ℂ) : A.det / D.det =
    (Matrix.fromBlocks (A - B * D⁻¹ * C) (-(B * D⁻¹)) (D⁻¹ * C) D⁻¹).det := by
  by_cases hD : IsUnit D.det
  · let := D.invertibleOfIsUnitDet hD
    have h1 : A - B * ⅟D * C - -(B * ⅟D) * D * (⅟D * C) = A := by
      rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc B (⅟D) D, invOf_mul_self, Matrix.mul_one,
        Matrix.mul_assoc, sub_neg_eq_add, sub_add_cancel]
    rw [← Matrix.invOf_eq_nonsing_inv, Matrix.det_fromBlocks₂₂, invOf_invOf, h1,
      Matrix.invOf_eq_nonsing_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, div_eq_inv_mul]
  · have h0 : D.det = 0 := by rwa [isUnit_iff_ne_zero, not_not] at hD
    have : Nonempty n := not_isEmpty_iff.1 fun _ => hD (by
      rw [Matrix.det_isEmpty]
      exact isUnit_one)
    rw [Matrix.nonsing_inv_apply_not_isUnit D hD, h0, div_zero, Matrix.zero_mul,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_zero, mul_zero]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X} {x : X}

/-- The determinant is smooth with the entries. -/
theorem isSmoothWithin_det {A : X → Matrix n n ℂ}
    (hA : ∀ i k, IsSmoothWithin (fun y => A y i k) s x) :
    IsSmoothWithin (fun y => (A y).det) s x := by
  choose F hF hAF using hA
  refine ⟨fun y => (Matrix.of fun i k => F i k y).det, ?_, ?_⟩
  · simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hF _ _)
  · filter_upwards [eventually_all.2 fun i => eventually_all.2 (hAF i)] with y hy
    exact congrArg Matrix.det (Matrix.ext hy)

/-- **The quotient of two determinants is smooth** if four combinations of the matrices are. -/
theorem isSmoothWithin_det_div {A B C D : X → Matrix n n ℂ}
    (h1 : ∀ i k, IsSmoothWithin (fun y => (D y)⁻¹ i k) s x)
    (h2 : ∀ i k, IsSmoothWithin (fun y => (B y * (D y)⁻¹) i k) s x)
    (h3 : ∀ i k, IsSmoothWithin (fun y => ((D y)⁻¹ * C y) i k) s x)
    (h4 : ∀ i k, IsSmoothWithin (fun y => (A y - B y * (D y)⁻¹ * C y) i k) s x) :
    IsSmoothWithin (fun y => (A y).det / (D y).det) s x := by
  have h : (fun y => (A y).det / (D y).det) = fun y => (Matrix.fromBlocks
      (A y - B y * (D y)⁻¹ * C y) (-(B y * (D y)⁻¹)) ((D y)⁻¹ * C y) (D y)⁻¹).det :=
    funext fun y => det_div_det_eq _ _ _ _
  rw [h]
  refine isSmoothWithin_det ?_
  rintro (i | i) (k | k)
  · exact h4 i k
  · obtain ⟨F, hF, h⟩ := h2 i k
    exact ⟨fun y => -F y, hF.neg, h.mono fun y hy => congrArg Neg.neg hy⟩
  · exact h3 i k
  · exact h1 i k

end FurtherTheory.Faithful

end
