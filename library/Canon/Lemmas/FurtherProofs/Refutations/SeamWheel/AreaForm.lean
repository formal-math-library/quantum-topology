/-
A primitive of the volume form of three-dimensional space.
-/
import Canon.Lemmas.FurtherProofs.Refutations.SeamWheel.Wedge

/-!
# A primitive of the volume form

The form `x₀ dx₁ ∧ dx₂` on `ℝ³` and its derivative.

## Main definitions

* `FurtherProofs.SeamWheel.areaForm`: the form.

## Main results

* `FurtherProofs.SeamWheel.extDeriv_areaForm`: its derivative is the volume form.

This file contains lemmas and auxiliary definitions only.
-/

open BVBFV
open scoped ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.SeamWheel

/-- The form `x₀ dx₁ ∧ dx₂`. -/
def areaForm (x : Fin 3 → ℝ) : (Fin 3 → ℝ) [⋀^Fin 2]→L[ℝ] ℝ :=
  x 0 • coordinateDet (ContinuousLinearMap.pi ![ContinuousLinearMap.proj 1,
    ContinuousLinearMap.proj 2])

theorem contDiff_areaForm : ContDiff ℝ ∞ areaForm :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).contDiff.smul contDiff_const

/-- Its derivative is the volume form. -/
theorem extDeriv_areaForm (x : Fin 3 → ℝ) :
    extDeriv areaForm x = coordinateDet (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) := by
  ext v
  rw [extDeriv_apply (contDiff_areaForm.differentiable (by simp) x)]
  have h : ∀ i : Fin 3, fderiv ℝ (fun x => areaForm x (i.removeNth v)) x (v i) =
      v i 0 * (Matrix.of fun j => ![i.removeNth v j 1, i.removeNth v j 2]).det := fun i => by
    have h1 : HasFDerivAt (fun x : Fin 3 → ℝ => areaForm x (i.removeNth v))
        ((Matrix.of fun j => ![i.removeNth v j 1, i.removeNth v j 2]).det •
          (ContinuousLinearMap.proj 0 : (Fin 3 → ℝ) →L[ℝ] ℝ)) x := by
      have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).hasFDerivAt
        (x := x) |>.const_mul (Matrix.of fun j => ![i.removeNth v j 1, i.removeNth v j 2]).det
      refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      show y 0 * coordinateDet _ (i.removeNth v) = _ * y 0
      rw [← wedgeValue_singleton_apply, wedgeValue_coordinateDet_singleton, mul_comm]
      refine congrArg (· * y 0) (congrArg Matrix.det (Matrix.ext fun j k => ?_))
      fin_cases k <;> rfl
    rw [h1.fderiv]
    exact mul_comm _ _
  simp only [h]
  rw [← wedgeValue_singleton_apply, wedgeValue_coordinateDet_singleton, Matrix.det_fin_three,
    Fin.sum_univ_three]
  simp only [Matrix.det_fin_two, Matrix.of_apply]
  simp [Fin.removeNth, Fin.succAbove]
  ring

end FurtherProofs.SeamWheel

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
