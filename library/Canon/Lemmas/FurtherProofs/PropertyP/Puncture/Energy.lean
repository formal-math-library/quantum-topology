/-
The squares of the curvature of a connection form and of its self-dual part.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Basic
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.Rescale

/-!
# The energy density of a form

## Main definitions

* `FurtherProofs.PropertyP.curvatureSq A x`: the square of the curvature.
* `FurtherProofs.PropertyP.selfDualSq A x`: the square of its self-dual part.

## Main results

* `FurtherProofs.PropertyP.curvatureSq_rescale`, `FurtherProofs.PropertyP.selfDualSq_rescale`:
  rescaled forms.
-/

open scoped ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

variable {A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]}
  {x c : EuclideanSpace ℝ (Fin 4)}

/-- The square of the curvature of the form `A`. -/
def curvatureSq (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i, ∑ j, ‖Local.formCurvature A x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2

/-- The square of the self-dual part of the curvature of the form `A`. -/
def selfDualSq (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  ∑ i, ‖selfDual (fun j l => Local.formCurvature A x (EuclideanSpace.single j 1)
    (EuclideanSpace.single l 1)) i‖ ^ 2

theorem curvatureSq_nonneg (A : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ])
    (x : EuclideanSpace ℝ (Fin 4)) : 0 ≤ curvatureSq A x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

set_option maxSynthPendingDepth 3 in
/-- The curvature of a smooth form is continuous. -/
theorem continuousAt_formCurvature (hA : ContDiffAt ℝ ∞ A x) (v w : EuclideanSpace ℝ (Fin 4)) :
    ContinuousAt (fun x => Local.formCurvature A x v w) x := by
  have h1 : ContinuousAt (fderiv ℝ A) x := (hA.fderiv_right (m := ∞) (by simp)).continuousAt
  have h2 (v) : ContinuousAt (fun x => A x v) x := hA.continuousAt.clm_apply continuousAt_const
  simp only [Local.formCurvature, Ring.lie_def]
  exact (((h1.clm_apply continuousAt_const).clm_apply continuousAt_const).sub
    ((h1.clm_apply continuousAt_const).clm_apply continuousAt_const)).add
    (((h2 v).mul (h2 w)).sub ((h2 w).mul (h2 v)))

theorem continuousAt_curvatureSq (hA : ContDiffAt ℝ ∞ A x) : ContinuousAt (curvatureSq A) x :=
  tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ =>
    (continuousAt_formCurvature hA _ _).norm.pow 2

/-- **The square of the curvature of a rescaled form.** -/
theorem curvatureSq_rescale {r : ℝ} {y : EuclideanSpace ℝ (Fin 4)}
    (hA : DifferentiableAt ℝ A (c + r • y)) :
    curvatureSq (rescale c r A) y = r ^ 4 * curvatureSq A (c + r • y) := by
  have h (v : ℍ[ℝ]) : ‖r ^ 2 • v‖ ^ 2 = r ^ 4 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (sq_nonneg r)]
    ring
  simp only [curvatureSq, formCurvature_rescale hA, h, Finset.mul_sum]

/-- The square of the self-dual part of the curvature of a rescaled form. -/
theorem selfDualSq_rescale {r : ℝ} {y : EuclideanSpace ℝ (Fin 4)}
    (hA : DifferentiableAt ℝ A (c + r • y)) :
    selfDualSq (rescale c r A) y = r ^ 4 * selfDualSq A (c + r • y) := by
  have h (v : ℍ[ℝ]) : ‖r ^ 2 • v‖ ^ 2 = r ^ 4 * ‖v‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (sq_nonneg r)]
    ring
  simp only [selfDualSq, selfDual, formCurvature_rescale hA, ← smul_add, h, Finset.mul_sum]

end FurtherProofs.PropertyP
