/-
The run of the last companion polygon.
-/
import Canon.Lemmas.Knot.CompanionChain.FinishMoves1
import Canon.Lemmas.Knot.CompanionChain.FinishMoves10
import Canon.Lemmas.Knot.CompanionChain.FinishMoves2
import Canon.Lemmas.Knot.CompanionChain.FinishMoves3
import Canon.Lemmas.Knot.CompanionChain.FinishMoves4
import Canon.Lemmas.Knot.CompanionChain.FinishMoves5
import Canon.Lemmas.Knot.CompanionChain.FinishMoves6
import Canon.Lemmas.Knot.CompanionChain.FinishMoves7
import Canon.Lemmas.Knot.CompanionChain.FinishMoves8
import Canon.Lemmas.Knot.CompanionChain.FinishMoves9

/-!
# The run of the last companion polygon

## Main results

* `Knot.CompanionChain.finish_run`: the steps lead from one end to the other.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- All the moves of the run of the last companion polygon. -/
def finishSteps : List Step :=
  finishSteps1 ++ finishSteps2 ++ finishSteps3 ++ finishSteps4 ++
    finishSteps5 ++ finishSteps6 ++ finishSteps7 ++ finishSteps8 ++
    finishSteps9 ++ finishSteps10 ++ finishSteps11 ++ finishSteps12 ++
    finishSteps13 ++ finishSteps14 ++ finishSteps15 ++ finishSteps16 ++
    finishSteps17 ++ finishSteps18 ++ finishSteps19

/-- **The run of the last companion polygon is checked.** -/
theorem finish_run :
    run finishSteps (scaleState 1000 [finish.getD 1 []]) = some finish19 := by
  simp only [finishSteps, List.append_assoc]
  exact
    append_run finish_run1 <|
    append_run finish_run2 <|
    append_run finish_run3 <|
    append_run finish_run4 <|
    append_run finish_run5 <|
    append_run finish_run6 <|
    append_run finish_run7 <|
    append_run finish_run8 <|
    append_run finish_run9 <|
    append_run finish_run10 <|
    append_run finish_run11 <|
    append_run finish_run12 <|
    append_run finish_run13 <|
    append_run finish_run14 <|
    append_run finish_run15 <|
    append_run finish_run16 <|
    append_run finish_run17 <|
    append_run finish_run18 <|
    finish_run19

end Knot.CompanionChain
