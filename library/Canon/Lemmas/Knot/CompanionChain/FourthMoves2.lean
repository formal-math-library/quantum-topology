/-
Checked moves of the stretch after the third slide, file 2.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.FourthEnds
import Canon.Lemmas.Knot.CompanionChain.FourthStates1

/-!
# Checked moves of the stretch after the third slide, file 2

## Main results

* `Knot.CompanionChain.fourth_run2`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 2 of the stretch after the third slide. -/
def fourthSteps2 : List Step := [
  .insert 1 0 (vertex 27237600000 72720000000 80100000000), .delete 1 1,
  .insert 1 11 (vertex 27240400000 72717200000 (-81400000000)), .delete 1 1,
  .insert 1 1 (vertex 27240400000 72717200000 (-482537600000)), .delete 1 297,
  .insert 1 29 (vertex 27229800000 72706600000 (-482537600000)), .delete 1 1,
  .insert 1 0 (vertex 27229800000 72706600000 (-81600000000)), .delete 1 1,
  .insert 1 11 (vertex 27227000000 72709400000 80300000000), .delete 1 1,
  .insert 1 0 (vertex 27227000000 72709400000 482537600000), .delete 1 1,
  .insert 3 11 (vertex 26963200693 72442800721 16888775588452), .delete 3 12, .delete 3 11,
  .delete 2 11, .insert 3 1 (vertex 26963200693 72442800721 16888775588544), .delete 3 11,
  .insert 3 2 (vertex 26963301071 72442799657 81199999977), .delete 3 11,
  .insert 3 10 (vertex 27557200251 73036798837 81199999984), .delete 3 11, .delete 3 1,
  .delete 2 0, .insert 3 6 (vertex 27557199279 73036799307 (-16884754498025)), .delete 3 10,
  .delete 3 9, .delete 2 4, .insert 3 1 (vertex 27557199279 73036799307 (-16884754498117)),
  .delete 3 9, .insert 3 2 (vertex 27557200251 73036798837 (-81199999984)), .delete 3 9,
  .insert 3 8 (vertex 26963301071 72442799657 (-81199999977)), .delete 3 9, .delete 3 1,
  .delete 2 0, .insert 3 6 (vertex 39000000850 527 80999999612), .delete 3 8,
  .insert 3 7 (vertex 27557201254 73036798458 81199999976), .delete 3 8, .delete 3 1, .delete 2 4,
  .insert 3 4 (vertex 27557201254 73036798458 (-81199999976)), .delete 3 7,
  .insert 3 6 (vertex 39000000896 444 (-80999999701)), .delete 3 7, .delete 3 1, .delete 2 2,
  .insert 3 5 (vertex 39000001000 (-12) 80999999000), .delete 3 6,
  .insert 3 5 (vertex 220999999047 (-303) 80999999047), .delete 3 6, .delete 3 1, .delete 2 3,
  .insert 1 38 (vertex 54400000000 (-150000000) (-80000000000)), .delete 1 1,
  .insert 1 296 (vertex 54400000000 (-150000000) (-81500000000))]

/-- The moves of part 2 are checked. -/
theorem fourth_run2 :
    run fourthSteps2 fourth1 =
      some fourth2 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
