/-
The stretch between the first and the second slide.
-/
import Canon.Lemmas.Knot.CompanionChain.SecondMoves1
import Canon.Lemmas.Knot.CompanionChain.SecondMoves10
import Canon.Lemmas.Knot.CompanionChain.SecondMoves11
import Canon.Lemmas.Knot.CompanionChain.SecondMoves12
import Canon.Lemmas.Knot.CompanionChain.SecondMoves13
import Canon.Lemmas.Knot.CompanionChain.SecondMoves2
import Canon.Lemmas.Knot.CompanionChain.SecondMoves3
import Canon.Lemmas.Knot.CompanionChain.SecondMoves4
import Canon.Lemmas.Knot.CompanionChain.SecondMoves5
import Canon.Lemmas.Knot.CompanionChain.SecondMoves6
import Canon.Lemmas.Knot.CompanionChain.SecondMoves7
import Canon.Lemmas.Knot.CompanionChain.SecondMoves8
import Canon.Lemmas.Knot.CompanionChain.SecondMoves9

/-!
# The stretch between the first and the second slide

## Main results

* `Knot.CompanionChain.second_run`: the steps lead from one end to the other.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of the stretch between the first and the second slide. -/
def secondSteps : List Step :=
  secondSteps1 ++ secondSteps2 ++ secondSteps3 ++ secondSteps4 ++ secondSteps5 ++
  secondSteps6 ++ secondSteps7 ++ secondSteps8 ++ secondSteps9 ++ secondSteps10 ++
  secondSteps11 ++ secondSteps12 ++ secondSteps13

/-- **The stretch between the first and the second slide is checked.** -/
theorem second_run :
    run secondSteps (scaleState chainScale secondStart) =
      some (scaleState chainScale secondEnd) := by
  simp only [secondSteps, List.append_assoc]
  exact append_run second_run1 <|
    append_run second_run2 <|
    append_run second_run3 <|
    append_run second_run4 <|
    append_run second_run5 <|
    append_run second_run6 <|
    append_run second_run7 <|
    append_run second_run8 <|
    append_run second_run9 <|
    append_run second_run10 <|
    append_run second_run11 <|
    append_run second_run12 <|
    second_run13

end Knot.CompanionChain
