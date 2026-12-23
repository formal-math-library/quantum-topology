/-
The ribbons and squares of a figure in space without their colours.
-/
import Canon.RibbonGraph.Diagram

/-!
# The shape of a figure

## Main definitions

* `FurtherNotions.KirbyRoute.shape`: the ribbons and squares of a figure in space, without colours.
-/

open RibbonGraphB CategoryTheory

namespace FurtherNotions.KirbyRoute

/-- The ribbons of a figure in space, with their tangent and framing vectors, and its squares,
without their colours. -/
def shape {C : Type*} [Category C] (T : Figure C) :
    Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × ℝ × ℝ × ℝ) × Set (unitSquare → ℝ × ℝ × ℝ) :=
  ((fun z => (z.1, z.2.1, z.2.2.1)) '' T.1, Prod.fst '' T.2)

end FurtherNotions.KirbyRoute
