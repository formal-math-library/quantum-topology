/-
The states at the ends of the first two slides are valid.
-/
import Canon.Lemmas.Knot.CompanionChain.FirstEnds
import Canon.Lemmas.Knot.CompanionChain.SecondEnds
import Canon.Lemmas.Knot.CompanionChain.ThirdEnds
import Mathlib.Tactic.IntervalCases

/-!
# The states at the ends of the first two slides are valid

## Main results

* `Knot.CompanionChain.isValid_firstStart`, `Knot.CompanionChain.isValid_secondStart`,
  `Knot.CompanionChain.isValid_thirdStart`: the states are valid.
-/

open Knot.PolygonChain

namespace Knot.CompanionChain

/-- A block of edges. -/
theorem firstStart_block0 : EdgesApartFrom firstStart (0 * 75) 75 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

/-- A block of edges. -/
theorem firstStart_block1 : EdgesApartFrom firstStart (1 * 75) 75 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

/-- The first state is valid. -/
theorem isValid_firstStart : IsValid firstStart :=
  isValid_of_blocks (w := 75) (m := 2) (by decide) (by decide +kernel) fun j hj => by
    interval_cases j
    · exact firstStart_block0
    · exact firstStart_block1

/-- A block of edges. -/
theorem secondStart_block0 : EdgesApartFrom secondStart (0 * 86) 86 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

/-- A block of edges. -/
theorem secondStart_block1 : EdgesApartFrom secondStart (1 * 86) 86 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

/-- The state after the first slide is valid. -/
theorem isValid_secondStart : IsValid secondStart :=
  isValid_of_blocks (w := 86) (m := 2) (by decide) (by decide +kernel) fun j hj => by
    interval_cases j
    · exact secondStart_block0
    · exact secondStart_block1

/-- The state after the second slide is valid. -/
theorem isValid_thirdStart : IsValid thirdStart :=
  isValid_of_blocks (w := 172) (m := 1) (by decide) (by decide +kernel) fun j hj => by
    interval_cases j
    exact edgesApartFrom_of_blockApartB (by decide +kernel)

end Knot.CompanionChain
