/-
Curves of period 2π as maps of the circle.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Curves of period 2π as maps of the circle

* `Knot.curveLoop`: a continuous curve of period `2π` as a map of the circle.
-/

noncomputable section

namespace Knot

/-- A continuous curve of period `2π` as a map of the circle. -/
def curveLoop {X : Type*} [TopologicalSpace X] (γ : ℝ → X) (hc : Continuous γ)
    (hp : Function.Periodic γ (2 * Real.pi)) : C(Circle, X) where
  toFun := hp.lift ∘ (AddCircle.homeomorphCircle (T := 2 * Real.pi) (by positivity)).symm
  continuous_toFun :=
    (show Continuous hp.lift from continuous_coinduced_dom.2 hc).comp (Homeomorph.continuous _)

/-- The loop of a curve at `exp (t i)` is the curve at `t`. -/
theorem curveLoop_exp {X : Type*} [TopologicalSpace X] (γ : ℝ → X) (hc : Continuous γ)
    (hp : Function.Periodic γ (2 * Real.pi)) (t : ℝ) : curveLoop γ hc hp (Circle.exp t) = γ t := by
  have h : (AddCircle.homeomorphCircle (T := 2 * Real.pi) (by positivity)).symm (Circle.exp t) =
      (t : AddCircle (2 * Real.pi)) := by
    rw [Homeomorph.symm_apply_eq, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    congr 1
    field_simp
  show hp.lift
    ((AddCircle.homeomorphCircle (T := 2 * Real.pi) (by positivity)).symm (Circle.exp t)) = _
  rw [h, Function.Periodic.lift_coe]

end Knot
