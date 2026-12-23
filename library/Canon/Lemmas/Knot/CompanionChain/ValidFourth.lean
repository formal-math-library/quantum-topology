/-
The state after the third slide is valid.
-/
import Canon.Lemmas.Knot.CompanionChain.ValidFourth1
import Canon.Lemmas.Knot.CompanionChain.ValidFourth2
import Canon.Lemmas.Knot.CompanionChain.ValidFourth3
import Mathlib.Tactic.IntervalCases

/-!
# The state after the third slide is valid

## Main results

* `Knot.CompanionChain.isValid_fourthStart`: the state is valid.
-/

open Knot.PolygonChain

namespace Knot.CompanionChain

/-- The state after the third slide is valid. -/
theorem isValid_fourthStart : IsValid fourthStart :=
  isValid_of_blocks (w := 47) (m := 7) (by decide) (by decide +kernel) fun j hj => by
    interval_cases j
    · exact fourthStart_block0
    · exact fourthStart_block1
    · exact fourthStart_block2
    · exact fourthStart_block3
    · exact fourthStart_block4
    · exact fourthStart_block5
    · exact fourthStart_block6

end Knot.CompanionChain
