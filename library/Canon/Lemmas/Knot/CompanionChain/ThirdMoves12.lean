/-
Checked moves of the stretch between the second and the third slide, file 12.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.ThirdEnds
import Canon.Lemmas.Knot.CompanionChain.ThirdStates2

/-!
# Checked moves of the stretch between the second and the third slide, file 12

## Main results

* `Knot.CompanionChain.third_run12`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 12 of the stretch between the second and the third slide. -/
def thirdSteps12 : List Step := [
  .delete 1 15, .delete 1 24, .delete 1 25, .delete 1 4, .delete 1 18, .delete 1 30, .delete 1 3,
  .delete 1 7, .delete 1 26, .delete 1 8, .delete 1 6, .delete 1 2, .delete 1 9,
  .insert 3 8 (vertex 39000200000 100000 80999900000), .delete 3 12,
  .insert 3 2 (vertex 39000200000 100000 (-80999900000)), .delete 3 12,
  .insert 3 2 (vertex 26963500000 72442800000 (-81200000000)), .delete 3 12,
  .insert 3 2 (vertex 26963400000 72442900000 (-16888813700000)), .delete 3 12,
  .insert 3 2 (vertex 27557100000 73036700000 (-16884794500000)), .delete 3 12,
  .insert 3 2 (vertex 27557200000 73036600000 (-81200100000)), .delete 3 12,
  .insert 3 2 (vertex 220999800000 (-100000) (-80999800000)), .delete 3 12,
  .insert 3 2 (vertex 220999800000 (-100000) 80999800000), .delete 3 12,
  .insert 3 2 (vertex 27557200000 73036600000 81200100000), .delete 3 12,
  .insert 3 2 (vertex 27557100000 73036700000 16888815400000), .delete 3 12,
  .insert 3 2 (vertex 26963300000 72442900000 16888815400000), .delete 3 12,
  .insert 3 2 (vertex 26963500000 72442800000 81200000000), .delete 3 12]

/-- The moves of part 12 are checked. -/
theorem third_run12 :
    run thirdSteps12 third11 =
      some (scaleState chainScale thirdEnd) :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
