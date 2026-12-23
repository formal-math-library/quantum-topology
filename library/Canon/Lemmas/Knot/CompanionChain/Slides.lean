/-
The three slides of the chain and the positions at its two ends.
-/
import Canon.Lemmas.Kirby.DualHandles.StateChain
import Canon.Lemmas.Knot.CompanionChain.FirstEnds
import Canon.Lemmas.Knot.CompanionChain.FourthEnds
import Canon.Lemmas.Knot.CompanionChain.SecondEnds
import Canon.Lemmas.Knot.CompanionChain.ThirdEnds

/-!
# The slides of the chain and its ends

The components are the circle, the companion, the Conway knot and its parallel.  The first two
slides move a strand of the knot and the one of its parallel, in opposite directions; the third
moves six strands of the companion.

## Main results

* `Knot.CompanionChain.first_slide`, `Knot.CompanionChain.second_slide`,
  `Knot.CompanionChain.third_slide`: the slides.
* `Knot.CompanionChain.isMeridians_start`, `Knot.CompanionChain.isMeridians_finish`: the ends.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The first slide. -/
theorem first_slide : IsSlide (stateLists 4 firstEnd) (stateLists 4 secondStart)
    [⟨1, 540000, true⟩, ⟨2, 541000, true⟩] false := by decide +kernel

/-- The second slide. -/
theorem second_slide : IsSlide (stateLists 4 secondEnd) (stateLists 4 thirdStart)
    [⟨1, 540000, false⟩, ⟨2, 541000, false⟩] false := by decide +kernel

/-- The third slide. -/
theorem third_slide : IsSlide (stateLists 4 thirdEnd) (stateLists 4 fourthStart)
    [⟨0, 540000, false⟩, ⟨0, 541000, false⟩, ⟨0, 542000, true⟩, ⟨0, 543000, true⟩,
      ⟨0, 544000, true⟩, ⟨0, 545000, false⟩] false := by decide +kernel

/-- At the start the companion is a square around the circle. -/
theorem isMeridians_start :
    IsMeridians (stateLists 4 firstStart) [((0 : Fin 3), 0, false)] := by decide +kernel

/-- The last state, with the squares starting at their first corners. -/
def finish : List (List Point) :=
  [fourthEnd.getD 0 [], fourthEnd.getD 1 [], meridianSquare 0 false, meridianSquare 1 false]

/-- It is the last state up to first vertices. -/
theorem isRotated_finish (i : Fin 4) : (fourthEnd.getD i []).IsRotated (finish.getD i []) := by
  fin_cases i
  exacts [⟨0, by decide +kernel⟩, ⟨0, by decide +kernel⟩, ⟨2, by decide +kernel⟩,
    ⟨3, by decide +kernel⟩]

/-- At the end the knot and its parallel are squares around the circle. -/
theorem isMeridians_finish :
    IsMeridians (stateLists 4 finish) [((1 : Fin 3), 0, false), ((2 : Fin 3), 1, false)] := by
  decide +kernel

end Knot.CompanionChain
