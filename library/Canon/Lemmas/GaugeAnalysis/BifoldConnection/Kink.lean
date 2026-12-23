/-
Continuous components with a kink are no bifold connection and no form.
-/
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# Smoothness of connections and forms

The components `|x₀| J dx₀` on space are continuous, take values in `so(3)` and follow the
law of change in one chart, but they have no derivative on the plane `x₀ = 0`.

## Main results

* `GaugeAnalysis.not_isConnection_kinkForm`, `GaugeAnalysis.not_isOneForm_kinkForm`.
-/

noncomputable section

namespace GaugeAnalysis

open Set InstantonWeb InstantonWeb.FlatModel
open scoped ContDiff

/-- The components `|x₀| J dx₀`. -/
def kinkForm : FrameOneForm (smoothAtlas 3) :=
  fun _ x μ => if μ = 0 then |x 0| • generator else 0

/-- They are continuous. -/
theorem continuous_kinkForm (μ : Fin 3) : Continuous fun x => kinkForm () x μ := by
  by_cases h : μ = 0
  · simp only [kinkForm, h, if_true]
    exact ((PiLp.continuous_apply 2 _ 0).abs).smul continuous_const
  · simp only [kinkForm, h, if_false]
    exact continuous_const

/-- Their component along the first axis has no derivative at the origin. -/
theorem not_contDiffOn_kinkForm :
    ¬ ContDiffOn ℝ ∞ (fun x => kinkForm () x 0) (univ : Set (Coord 3)) := fun h => by
  have hd : DifferentiableAt ℝ (fun x => kinkForm () x 0) 0 :=
    (h.differentiableOn (by simp)).differentiableAt Filter.univ_mem
  have hl : DifferentiableAt ℝ (fun t : ℝ => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 :=
    differentiableAt_id.smul_const _
  have he : DifferentiableAt ℝ
      (fun t : ℝ => innerEnd (kinkForm () (t • EuclideanSpace.single 0 1) 0) generator) 0 := by
    have h1 := DifferentiableAt.comp (g := fun x => kinkForm () x 0)
      (f := fun t : ℝ => t • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 (by simpa using hd) hl
    simp only [innerEnd]
    refine DifferentiableAt.div_const (DifferentiableAt.fun_sum fun k _ => ?_) _
    exact (h1.clm_apply (differentiableAt_const _)).inner ℝ (differentiableAt_const _)
  refine not_differentiableAt_abs_zero (he.congr_of_eventuallyEq (Filter.Eventually.of_forall ?_))
  intro t
  simp [kinkForm, innerEnd, generator, ofMatrix_apply, Fin.sum_univ_three, PiLp.inner_apply]

/-- **Connections are smooth**: the continuous components `|x₀| J dx₀` are none. -/
theorem not_isConnection_kinkForm : ¬ trivialBundle.IsConnection kinkForm :=
  fun h => not_contDiffOn_kinkForm (h.1 () 0)

/-- **Forms are smooth**: the continuous components `|x₀| J dx₀` are no 1-form. -/
theorem not_isOneForm_kinkForm : ¬ trivialBundle.IsOneForm kinkForm :=
  fun h => not_contDiffOn_kinkForm (h.1 () 0)

end GaugeAnalysis

end
