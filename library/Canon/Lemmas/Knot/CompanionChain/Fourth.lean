/-
The stretch after the third slide.
-/
import Canon.Lemmas.Knot.CompanionChain.FourthMoves1
import Canon.Lemmas.Knot.CompanionChain.FourthMoves2
import Canon.Lemmas.Knot.CompanionChain.FourthMoves3
import Canon.Lemmas.Knot.CompanionChain.FourthMoves4
import Canon.Lemmas.Knot.CompanionChain.FourthMoves5
import Canon.Lemmas.Knot.CompanionChain.FourthMoves6

/-!
# The stretch after the third slide

## Main results

* `Knot.CompanionChain.fourth_run`: the steps lead from one end to the other.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of the stretch after the third slide. -/
def fourthSteps : List Step :=
  fourthSteps1 ++ fourthSteps2 ++ fourthSteps3 ++ fourthSteps4 ++ fourthSteps5 ++ fourthSteps6

/-- **The stretch after the third slide is checked.** -/
theorem fourth_run :
    run fourthSteps (scaleState chainScale fourthStart) =
      some (scaleState chainScale fourthEnd) := by
  simp only [fourthSteps, List.append_assoc]
  exact append_run fourth_run1 <|
    append_run fourth_run2 <|
    append_run fourth_run3 <|
    append_run fourth_run4 <|
    append_run fourth_run5 <|
    fourth_run6

end Knot.CompanionChain
