/-
First lemmas: solutions of one degree.
-/
import Canon.Lemmas.FloerApplications.Taubes.CylinderCauchy
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Solutions of one degree: first lemmas
-/

open scoped ContDiff
open Set Filter FarFloer.Taubes

noncomputable section

namespace GaugeAnalysis

variable {σ : ℝ → ℝ}

/-- The equation of a product with a periodic field on a set of points. -/
theorem dbarField_mul {f g : ℝ → ℝ → ℂ} {s t : ℝ}
    (hf : DifferentiableAt ℝ (fun s' => f s' t) s) (hf' : DifferentiableAt ℝ (f s) t)
    (hg : DifferentiableAt ℝ (fun s' => g s' t) s) (hg' : DifferentiableAt ℝ (g s) t) :
    dbarField (fun s t => f s t * g s t) s t =
      dbarField f s t * g s t + f s t * dbarField g s t := by
  simp only [dbarField, timeDerivative, circleDerivative]
  rw [deriv_fun_mul hf hg, deriv_fun_mul hf' hg']
  ring

end GaugeAnalysis

end
