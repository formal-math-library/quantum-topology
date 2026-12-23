/-
The part of a figure in a set.
-/
import Canon.RibbonGraph.Diagram

/-!
# The part of a figure in a set

## Main definitions

* `FurtherNotions.KirbyCable.inside`: the ribbons in a set, and the coupons that meet it.
-/

open CategoryTheory Set RibbonGraphB

namespace FurtherNotions.KirbyCable

/-- The part of a figure in a set. -/
def inside {C : Type*} [Category* C] (K : Set (ℝ × ℝ × ℝ)) (T : Figure C) : Figure C :=
  ({z | z ∈ T.1 ∧ z.1 ∈ K}, {w | w ∈ T.2 ∧ (range w.1 ∩ K).Nonempty})

end FurtherNotions.KirbyCable
