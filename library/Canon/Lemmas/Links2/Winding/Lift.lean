import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# End points of lifts through the exponential

The lift of a path through `t ↦ e ^ (i t)` or through the complex exponential with a given starting
point differs from any other continuous choice of the angle or of the logarithm by a constant.
-/

open scoped unitInterval

namespace Published2.Winding

/-- The end of the lift of a path in the circle that starts at `e`, from any continuous angle
`θ`. -/
theorem circle_liftPath_one {γ : C(I, Circle)} {θ : I → ℝ} (hθ : Continuous θ)
    (h : ∀ t, Circle.exp (θ t) = γ t) (e : ℝ) (he : γ 0 = Circle.exp e) :
    Circle.isCoveringMap_exp.liftPath γ e he 1 = θ 1 + (e - θ 0) := by
  have key : (⟨fun t => θ t + (e - θ 0), by fun_prop⟩ : C(I, ℝ)) =
      Circle.isCoveringMap_exp.liftPath γ e he := by
    refine (Circle.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext fun t => ?_, by simp⟩
    simp [Circle.exp_add, Circle.exp_sub, h, ← he]
  exact (congrArg (fun f : C(I, ℝ) => f 1) key).symm

/-- The end of the lift of a path in the punctured plane that starts at `e`, from any continuous
logarithm `l`. -/
theorem complex_liftPath_one {γ : C(I, {z : ℂ // z ≠ 0})} {l : I → ℂ} (hl : Continuous l)
    (h : ∀ t, Complex.exp (l t) = γ t) (e : ℂ)
    (he : γ 0 = ⟨Complex.exp e, Complex.exp_ne_zero e⟩) :
    Complex.isCoveringMap_exp.liftPath γ e he 1 = l 1 + (e - l 0) := by
  have key : (⟨fun t => l t + (e - l 0), by fun_prop⟩ : C(I, ℂ)) =
      Complex.isCoveringMap_exp.liftPath γ e he := by
    refine (Complex.isCoveringMap_exp.eq_liftPath_iff' _).2 ⟨funext fun t =>
      Subtype.ext ?_, by simp⟩
    have h₀ : (γ 0 : ℂ) = Complex.exp e := congrArg Subtype.val he
    simp [Complex.exp_add, Complex.exp_sub, h, h₀]
  exact (congrArg (fun f : C(I, ℂ) => f 1) key).symm

end Published2.Winding
