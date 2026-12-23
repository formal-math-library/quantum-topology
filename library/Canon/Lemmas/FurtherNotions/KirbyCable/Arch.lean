/-
Arches in the cube.
-/
import Canon.RibbonGraph.Boundary
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Arches

A curve of a diagram is an arch if it starts on one of the two faces of the cube on the left of the
middle line, has one turning point of the height over that line, and comes back to the face on its
right.

* `FurtherNotions.KirbyCable.IsArch`: the curve is an arch with its ends on the given face.
-/

open Set RibbonGraphB

namespace FurtherNotions.KirbyCable

/-- A curve runs over the cube as an arch with its ends on the face `top`: from the left to the
right of the line `y = 1 / 2`, away from the face on the left of this line and back to it on its
right. -/
structure IsArch (top : Bool) (γ : ℝ → ℝ × ℝ × ℝ) : Prop where
  left : ∀ t ∈ Ico (0 : ℝ) (1 / 2), (γ t).2.1 < 1 / 2 ∧ outward top * (deriv γ t).2.2 < 0
  right : ∀ t ∈ Ioc (1 / 2 : ℝ) 1, 1 / 2 < (γ t).2.1 ∧ 0 < outward top * (deriv γ t).2.2
  middle : (γ (1 / 2)).2.1 = 1 / 2 ∧ 0 < (deriv γ (1 / 2)).2.1 ∧ (deriv γ (1 / 2)).2.2 = 0 ∧
    0 < outward top * iteratedDeriv 2 (fun t => (γ t).2.2) (1 / 2)

end FurtherNotions.KirbyCable
