/-
Checked moves of the run of the last companion polygon, file 1.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.FinishStates1
import Canon.Lemmas.Knot.CompanionChain.Slides

/-!
# Checked moves of the run of the last companion polygon, file 1

## Main results

* `Knot.CompanionChain.finish_run1` to `Knot.CompanionChain.finish_run2`:
  checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 1 of the run of the last companion polygon. -/
def finishSteps1 : List Step :=
  [.delete 0 0, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 3, .delete 0 1, .delete 0 2,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 2, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 2, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 2,
   .delete 0 1, .delete 0 1, .delete 0 8, .delete 0 1, .delete 0 1, .delete 0 3, .delete 0 1,
   .delete 0 2, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 3, .delete 0 4,
   .delete 0 2, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 4, .delete 0 3,
   .delete 0 1, .delete 0 1, .delete 0 4, .delete 0 1, .delete 0 1, .delete 0 5, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 4, .delete 0 2, .delete 0 1, .delete 0 8,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 2, .delete 0 3, .delete 0 1]

/-- The moves of part 1 are checked. -/
theorem finish_run1 :
    run finishSteps1 (scaleState 1000 [finish.getD 1 []]) =
      some finish1 :=
  eq_some_of_shifted (by decide +kernel)

/-- The moves of part 2 of the run of the last companion polygon. -/
def finishSteps2 : List Step :=
  [.delete 0 1, .delete 0 1, .delete 0 3, .delete 0 4, .delete 0 2, .delete 0 1, .delete 0 8,
   .delete 0 1, .delete 0 1, .delete 0 2, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 2,
   .delete 0 3, .delete 0 3, .delete 0 5, .delete 0 1, .delete 0 3, .delete 0 3, .delete 0 1,
   .delete 0 8, .delete 0 1, .delete 0 1, .delete 0 6, .delete 0 1, .delete 0 1, .delete 0 3,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 2,
   .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 5, .delete 0 1, .delete 0 2, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 5, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 7, .delete 0 4, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 3,
   .delete 0 9, .delete 0 5, .delete 0 1, .delete 0 4, .delete 0 1, .delete 0 4, .delete 0 1,
   .delete 0 15, .delete 0 3, .delete 0 1, .delete 0 1, .delete 0 5, .delete 0 1, .delete 0 2,
   .delete 0 14, .delete 0 2, .delete 0 1, .delete 0 1, .delete 0 1, .delete 0 3, .delete 0 2,
   .delete 0 7, .delete 0 3, .delete 0 7, .delete 0 1, .delete 0 11, .delete 0 1, .delete 0 1,
   .delete 0 1, .delete 0 1, .delete 0 9, .delete 0 1, .delete 0 1, .delete 0 5, .delete 0 15,
   .delete 0 1, .delete 0 1, .delete 0 9, .delete 0 9, .delete 0 12]

/-- The moves of part 2 are checked. -/
theorem finish_run2 :
    run finishSteps2 finish1 =
      some finish2 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
