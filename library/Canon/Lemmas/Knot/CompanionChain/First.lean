/-
The stretch before the first slide.
-/
import Canon.Lemmas.Knot.CompanionChain.FirstMoves1
import Canon.Lemmas.Knot.CompanionChain.FirstMoves2
import Canon.Lemmas.Knot.CompanionChain.FirstMoves3
import Canon.Lemmas.Knot.CompanionChain.FirstMoves4

/-!
# The stretch before the first slide

## Main results

* `Knot.CompanionChain.first_run`: the steps lead from one end to the other.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of the stretch before the first slide. -/
def firstSteps : List Step :=
  firstSteps1 ++ firstSteps2 ++ firstSteps3 ++ firstSteps4

/-- **The stretch before the first slide is checked.** -/
theorem first_run :
    run firstSteps (scaleState chainScale firstStart) =
      some (scaleState chainScale firstEnd) := by
  simp only [firstSteps, List.append_assoc]
  exact append_run first_run1 <|
    append_run first_run2 <|
    append_run first_run3 <|
    first_run4

end Knot.CompanionChain
