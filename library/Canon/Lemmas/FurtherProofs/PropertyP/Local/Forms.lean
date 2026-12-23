/-
One-forms with values in a division algebra on normed spaces: gauge transformations and curvature.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Connection forms in coordinates

The local theory of connections on twisted bundles treats one-forms `A : E → E →L[ℝ] ℍ[ℝ]` on a
normed space, the readings of connections in charts.

## Main definitions

* `FurtherProofs.PropertyP.Local.gaugeForm u A`: the transform `u⁻¹ A u + u⁻¹ du`.
* `FurtherProofs.PropertyP.Local.formCurvature A x v w`: the curvature `dA + A ∧ A`.

## Main results

* `FurtherProofs.PropertyP.Local.formCurvature_gaugeForm`: the curvature of a transform.
-/

open scoped ContDiff

noncomputable section

namespace FurtherProofs.PropertyP.Local

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedDivisionRing 𝔸] [NormedAlgebra ℝ 𝔸] {u : E → 𝔸} {A : E → E →L[ℝ] 𝔸} {x : E}

/-- The transform `u⁻¹ A u + u⁻¹ du` of the one-form `A` by the function `u`. -/
def gaugeForm (u : E → 𝔸) (A : E → E →L[ℝ] 𝔸) (x : E) : E →L[ℝ] 𝔸 :=
  ContinuousLinearMap.mul ℝ 𝔸 (u x)⁻¹ ∘L
    ((ContinuousLinearMap.mul ℝ 𝔸).flip (u x) ∘L A x + fderiv ℝ u x)

theorem gaugeForm_apply (u : E → 𝔸) (A : E → E →L[ℝ] 𝔸) (x w : E) :
    gaugeForm u A x w = (u x)⁻¹ * A x w * u x + (u x)⁻¹ * fderiv ℝ u x w := by
  simp [gaugeForm, mul_assoc]

/-- The curvature `dA + A ∧ A` of the one-form `A` on two vectors. -/
def formCurvature (A : E → E →L[ℝ] 𝔸) (x v w : E) : 𝔸 :=
  fderiv ℝ A x v w - fderiv ℝ A x w v + ⁅A x v, A x w⁆

/-- The transform of a form that is smooth on a set by a smooth function is smooth on the set. -/
theorem contDiffWithinAt_gaugeForm {n : WithTop ℕ∞} {s : Set E} (hu : ContDiffAt ℝ (n + 1) u x)
    (hu0 : u x ≠ 0) (hA : ContDiffWithinAt ℝ n A s x) :
    ContDiffWithinAt ℝ n (gaugeForm u A) s x := by
  have h0 : ContDiffAt ℝ n u x := hu.of_le le_self_add
  have h1 : ContDiffAt ℝ n (fun y => (u y)⁻¹) x := by
    have h2 : ContDiffAt ℝ n (fun z : 𝔸 => z⁻¹) (u x) := by
      simpa [Ring.inverse_eq_inv'] using contDiffAt_ringInverse ℝ (n := n) (Units.mk0 (u x) hu0)
    exact h2.comp x h0
  have h2 : ContDiffAt ℝ n (fun y => (ContinuousLinearMap.mul ℝ 𝔸).flip (u y)) x :=
    (ContinuousLinearMap.mul ℝ 𝔸).flip.contDiff.contDiffAt.comp x h0
  have h4 : ContDiffAt ℝ n (fun y => ContinuousLinearMap.mul ℝ 𝔸 (u y)⁻¹) x :=
    (ContinuousLinearMap.mul ℝ 𝔸).contDiff.contDiffAt.comp x h1
  have h5 : ContDiffAt ℝ n (fderiv ℝ u) x := hu.fderiv_right le_rfl
  exact h4.contDiffWithinAt.clm_comp ((h2.contDiffWithinAt.clm_comp hA).add h5.contDiffWithinAt)

/-- The transform of a smooth form by a smooth function is smooth. -/
theorem contDiffAt_gaugeForm {n : WithTop ℕ∞} (hu : ContDiffAt ℝ (n + 1) u x) (hu0 : u x ≠ 0)
    (hA : ContDiffAt ℝ n A x) : ContDiffAt ℝ n (gaugeForm u A) x :=
  contDiffWithinAt_gaugeForm hu hu0 hA

/-- **The curvature of a gauge transform.** -/
theorem formCurvature_gaugeForm (hu : ContDiffAt ℝ 2 u x) (hu0 : u x ≠ 0)
    (hA : ContDiffAt ℝ 1 A x) (v w : E) :
    formCurvature (gaugeForm u A) x v w = (u x)⁻¹ * formCurvature A x v w * u x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt two_ne_zero
  have hinv : HasFDerivAt (fun y => (u y)⁻¹) _ x :=
    (hasFDerivAt_inv' (𝕜 := ℝ) hu0).comp x hu1.hasFDerivAt
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have key : ∀ v w, fderiv ℝ (gaugeForm u A) x v w =
      -((u x)⁻¹ * fderiv ℝ u x v * (u x)⁻¹) * A x w * u x +
        (u x)⁻¹ * fderiv ℝ A x v w * u x + (u x)⁻¹ * A x w * fderiv ℝ u x v -
        (u x)⁻¹ * fderiv ℝ u x v * (u x)⁻¹ * fderiv ℝ u x w +
        (u x)⁻¹ * fderiv ℝ (fderiv ℝ u) x v w := fun v w => by
    have h1 : HasFDerivAt (fun y => A y w) ((fderiv ℝ A x).flip w) x := by
      simpa using (hA.differentiableAt one_ne_zero).hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have h2 : HasFDerivAt (fun y => fderiv ℝ u y w) ((fderiv ℝ (fderiv ℝ u) x).flip w) x := by
      simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    have h3 : HasFDerivAt (fun y => (u y)⁻¹ * A y w * u y + (u y)⁻¹ * fderiv ℝ u y w) _ x :=
      ((hinv.mul' h1).mul' hu1.hasFDerivAt).add (hinv.mul' h2)
    have h4 : DifferentiableAt ℝ (gaugeForm u A) x :=
      (contDiffAt_gaugeForm (n := 1) hu hu0 hA).differentiableAt one_ne_zero
    have h5 : HasFDerivAt (fun y => gaugeForm u A y w) ((fderiv ℝ (gaugeForm u A) x).flip w) x := by
      simpa using h4.hasFDerivAt.clm_apply (hasFDerivAt_const w x)
    simp only [gaugeForm_apply] at h5
    have h6 := DFunLike.congr_fun (h5.unique h3) v
    rw [ContinuousLinearMap.flip_apply] at h6
    rw [h6]
    simp [mul_assoc]
    abel
  have hsymm : fderiv ℝ (fderiv ℝ u) x v w = fderiv ℝ (fderiv ℝ u) x w v :=
    (hu.isSymmSndFDerivAt (by simp)).eq v w
  have hG : ∀ X : 𝔸, u x * ((u x)⁻¹ * X) = X := fun X => by
    rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
  simp only [formCurvature, key, hsymm, gaugeForm_apply, Ring.lie_def, mul_add, add_mul, mul_sub,
    sub_mul, mul_assoc, hG, neg_mul]
  abel

end FurtherProofs.PropertyP.Local
