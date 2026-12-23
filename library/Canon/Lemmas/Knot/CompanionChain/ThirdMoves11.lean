/-
Checked moves of the stretch between the second and the third slide, file 11.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.ThirdEnds
import Canon.Lemmas.Knot.CompanionChain.ThirdStates2

/-!
# Checked moves of the stretch between the second and the third slide, file 11

## Main results

* `Knot.CompanionChain.third_run11`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 11 of the stretch between the second and the third slide. -/
def thirdSteps11 : List Step := [
  .insert 1 8 (vertex (-22740200000) 22644800000 (-90000000000)), .delete 1 1,
  .insert 1 0 (vertex (-22740200000) 22644800000 90000000000), .delete 1 1,
  .insert 1 3 (vertex (-22659900000) 22567300000 90000000000), .delete 1 1,
  .insert 1 0 (vertex (-22659900000) 22567300000 (-90000000000)), .delete 1 1,
  .insert 1 31 (vertex (-22919800000) 22837600000 (-90000000000)), .delete 1 1,
  .insert 1 0 (vertex (-22919800000) 22837600000 90000000000), .delete 1 1,
  .insert 1 8 (vertex (-22730100000) 22645300000 (-90000000000)), .delete 1 1,
  .insert 1 0 (vertex (-22730100000) 22645300000 90000000000), .delete 1 1,
  .insert 1 3 (vertex (-22641900000) 22559800000 90000000000), .delete 1 1,
  .insert 1 0 (vertex (-22641900000) 22559800000 (-90000000000)), .delete 1 1,
  .insert 3 6 (vertex 26963300993 72442799886 (-81200000059)), .delete 3 10,
  .insert 3 0 (vertex 26963300997 72442799923 81200000238), .delete 3 10,
  .insert 3 1 (vertex 39000000866 611 80999999704), .insert 2 5 (vertex 39000000000 0 81000000000),
  .insert 3 1 (vertex 26963300997 72442799923 (-81200000238)), .delete 3 1,
  .insert 3 10 (vertex 39000000848 530 80999999617), .delete 3 11,
  .insert 3 1 (vertex 39000000894 448 (-80999999706)),
  .insert 2 1 (vertex 39000000000 0 (-81000000000)),
  .insert 3 7 (vertex 27557200001 73036799000 81200000172), .delete 3 12,
  .insert 3 0 (vertex 27557199944 73036799002 (-81200000300)), .delete 3 12,
  .insert 3 1 (vertex 220999998350 (-305) (-80999999505)),
  .insert 2 6 (vertex 221000000000 0 (-81000000000)),
  .insert 3 2 (vertex 27557199944 73036799002 81200000300), .delete 3 13,
  .insert 3 0 (vertex 220999999035 (-264) (-80999999192)), .delete 3 13,
  .insert 3 1 (vertex 220999999033 (-256) 80999999187),
  .insert 2 1 (vertex 221000000000 0 81000000000),
  .insert 3 0 (vertex 220999999035 (-264) (-80999999191)), .delete 3 14,
  .insert 1 31 (vertex 54500000000 0 80000000000),
  .insert 1 1 (vertex 54500000000 0 (-80000000000)),
  .insert 1 80 (vertex 54400000000 0 (-80000000000)),
  .insert 1 1 (vertex 54400000000 0 80000000000),
  .insert 1 207 (vertex 54300000000 0 (-80000000000)),
  .insert 1 1 (vertex 54300000000 0 80000000000),
  .insert 1 90 (vertex 54200000000 0 (-80000000000)),
  .insert 1 1 (vertex 54200000000 0 80000000000), .insert 1 88 (vertex 54100000000 0 80000000000),
  .insert 1 1 (vertex 54100000000 0 (-80000000000)),
  .insert 1 210 (vertex 54000000000 0 80000000000),
  .insert 1 1 (vertex 54000000000 0 (-80000000000)), .delete 2 4, .delete 3 5, .delete 3 6,
  .delete 2 6, .delete 1 151, .delete 1 21, .delete 1 18, .delete 1 8, .delete 1 15]

/-- The moves of part 11 are checked. -/
theorem third_run11 :
    run thirdSteps11 third10 =
      some third11 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
