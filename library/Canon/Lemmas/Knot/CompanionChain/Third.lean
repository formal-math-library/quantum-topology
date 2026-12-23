/-
The stretch between the second and the third slide.
-/
import Canon.Lemmas.Knot.CompanionChain.ThirdMoves1
import Canon.Lemmas.Knot.CompanionChain.ThirdMoves10
import Canon.Lemmas.Knot.CompanionChain.ThirdMoves11
import Canon.Lemmas.Knot.CompanionChain.ThirdMoves12
import Canon.Lemmas.Knot.CompanionChain.ThirdMoves2
import Canon.Lemmas.Knot.CompanionChain.ThirdMoves3
import Canon.Lemmas.Knot.CompanionChain.ThirdMoves4
import Canon.Lemmas.Knot.CompanionChain.ThirdMoves5
import Canon.Lemmas.Knot.CompanionChain.ThirdMoves6
import Canon.Lemmas.Knot.CompanionChain.ThirdMoves7
import Canon.Lemmas.Knot.CompanionChain.ThirdMoves8
import Canon.Lemmas.Knot.CompanionChain.ThirdMoves9

/-!
# The stretch between the second and the third slide

## Main results

* `Knot.CompanionChain.third_run`: the steps lead from one end to the other.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of the stretch between the second and the third slide. -/
def thirdSteps : List Step :=
  thirdSteps1 ++ thirdSteps2 ++ thirdSteps3 ++ thirdSteps4 ++ thirdSteps5 ++ thirdSteps6 ++
  thirdSteps7 ++ thirdSteps8 ++ thirdSteps9 ++ thirdSteps10 ++ thirdSteps11 ++ thirdSteps12

/-- **The stretch between the second and the third slide is checked.** -/
theorem third_run :
    run thirdSteps (scaleState chainScale thirdStart) =
      some (scaleState chainScale thirdEnd) := by
  simp only [thirdSteps, List.append_assoc]
  exact append_run third_run1 <|
    append_run third_run2 <|
    append_run third_run3 <|
    append_run third_run4 <|
    append_run third_run5 <|
    append_run third_run6 <|
    append_run third_run7 <|
    append_run third_run8 <|
    append_run third_run9 <|
    append_run third_run10 <|
    append_run third_run11 <|
    third_run12

end Knot.CompanionChain
