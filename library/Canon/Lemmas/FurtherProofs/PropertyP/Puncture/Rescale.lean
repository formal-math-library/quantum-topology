/-
Connection forms in rescaled coordinates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Local.Forms

/-!
# Rescaled forms

## Main definitions

* `FurtherProofs.PropertyP.rescale c r A`: the pull-back of the form `A` along `y ↦ c + r y`.

## Main results

* `FurtherProofs.PropertyP.gaugeForm_rescale`: gauge transformations.
* `FurtherProofs.PropertyP.formCurvature_rescale`: the curvature.
-/

open scoped ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {𝔸 : Type*} [NormedDivisionRing 𝔸] [NormedAlgebra ℝ 𝔸] {u : E → 𝔸} {A : E → E →L[ℝ] 𝔸}
  {c y : E} {r : ℝ}

/-- The pull-back of the form `A` along the map `y ↦ c + r y`. -/
def rescale (c : E) (r : ℝ) (A : E → E →L[ℝ] 𝔸) (y : E) : E →L[ℝ] 𝔸 :=
  r • A (c + r • y)

theorem hasFDerivAt_add_smul (c : E) (r : ℝ) (y : E) :
    HasFDerivAt (fun y => c + r • y) (r • ContinuousLinearMap.id ℝ E) y :=
  ((hasFDerivAt_id y).const_smul r).const_add c

theorem contDiffAt_rescale {n : WithTop ℕ∞} (hA : ContDiffAt ℝ n A (c + r • y)) :
    ContDiffAt ℝ n (rescale c r A) y := by
  have h : ContDiffAt ℝ n (fun y => c + r • y) y := by fun_prop
  exact (hA.comp y h).const_smul r

/-- **The transform of a rescaled form.** -/
theorem gaugeForm_rescale (hu : DifferentiableAt ℝ u (c + r • y)) :
    Local.gaugeForm (fun y => u (c + r • y)) (rescale c r A) y =
      rescale c r (Local.gaugeForm u A) y := by
  ext w
  have h := (hu.hasFDerivAt.comp y (hasFDerivAt_add_smul c r y)).fderiv
  rw [Function.comp_def] at h
  rw [Local.gaugeForm_apply, rescale, rescale, h, smul_apply, smul_apply, Local.gaugeForm_apply]
  simp [smul_add]

/-- **The curvature of a rescaled form.** -/
theorem formCurvature_rescale (hA : DifferentiableAt ℝ A (c + r • y)) (v w : E) :
    Local.formCurvature (rescale c r A) y v w = r ^ 2 • Local.formCurvature A (c + r • y) v w := by
  have h1 := (hA.hasFDerivAt.comp y (hasFDerivAt_add_smul c r y)).const_smul r
  have h : fderiv ℝ (rescale c r A) y = _ := h1.fderiv
  rw [Local.formCurvature, Local.formCurvature, h]
  simp only [rescale, Ring.lie_def, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_mul_smul_comm, smul_smul]
  match_scalars <;> ring

end FurtherProofs.PropertyP
