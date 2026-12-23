/-
Checked moves of the stretch after the third slide, file 1.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.FourthEnds
import Canon.Lemmas.Knot.CompanionChain.FourthStates1

/-!
# Checked moves of the stretch after the third slide, file 1

## Main results

* `Knot.CompanionChain.fourth_run1`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 1 of the stretch after the third slide. -/
def fourthSteps1 : List Step := [
  .insert 3 11 (vertex 26963300997 72442799923 81200000238), .delete 3 12,
  .insert 3 0 (vertex 26963200707 72442800707 16888815599000), .delete 3 12,
  .insert 3 0 (vertex 27557199279 73036799307 16888815599000), .delete 3 12,
  .insert 3 0 (vertex 27557199944 73036799002 81200000300), .delete 3 12,
  .insert 3 0 (vertex 220999999033 (-256) 80999999187), .delete 3 12,
  .insert 3 0 (vertex 220999999035 (-264) (-80999999191)), .delete 3 12,
  .insert 3 0 (vertex 27557199944 73036799002 (-81200000300)), .delete 3 12,
  .insert 3 0 (vertex 27557199293 73036799293 (-16884794499897)), .delete 3 12,
  .insert 3 0 (vertex 26963300693 72442800721 (-16888815590324)), .delete 3 12,
  .insert 3 0 (vertex 26963300997 72442799923 (-81200000238)), .delete 3 12,
  .insert 3 0 (vertex 39000000894 448 (-80999999706)), .delete 3 12,
  .insert 3 0 (vertex 39000000848 530 80999999617), .delete 3 12,
  .insert 1 20 (vertex 27235100000 72711900000 (-482537600000)), .delete 1 1,
  .insert 1 0 (vertex 27235100000 72711900000 (-81500000000)), .delete 1 1,
  .insert 1 11 (vertex 27232300000 72714700000 80200000000), .delete 1 1,
  .insert 1 0 (vertex 27232300000 72714700000 482537600000), .delete 1 1,
  .insert 1 35 (vertex 27224500000 72701300000 (-482537600000)), .delete 1 1,
  .insert 1 0 (vertex 27224500000 72701300000 (-81700000000)), .delete 1 1,
  .insert 1 11 (vertex 27221700000 72704100000 80400000000), .delete 1 1,
  .insert 1 0 (vertex 27221700000 72704100000 482537600000), .delete 1 1,
  .insert 1 33 (vertex 27211100000 72693500000 482537600000), .delete 1 1,
  .insert 1 0 (vertex 27211100000 72693500000 80600000000), .delete 1 1,
  .insert 1 11 (vertex 27213900000 72690700000 (-81900000000)), .delete 1 1,
  .insert 1 1 (vertex 27213900000 72690700000 (-482537600000)), .delete 1 297,
  .insert 1 42 (vertex 27216400000 72698800000 482537600000), .delete 1 1,
  .insert 1 0 (vertex 27216400000 72698800000 80500000000), .delete 1 1,
  .insert 1 11 (vertex 27219200000 72696000000 (-81800000000)), .delete 1 1,
  .insert 1 1 (vertex 27219200000 72696000000 (-482537600000)), .delete 1 297,
  .insert 1 35 (vertex 27237600000 72720000000 482537600000), .delete 1 1]

/-- The moves of part 1 are checked. -/
theorem fourth_run1 :
    run fourthSteps1 (scaleState chainScale fourthStart) =
      some fourth1 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
