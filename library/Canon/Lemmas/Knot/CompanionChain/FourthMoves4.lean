/-
Checked moves of the stretch after the third slide, file 4.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.FourthEnds
import Canon.Lemmas.Knot.CompanionChain.FourthStates1

/-!
# Checked moves of the stretch after the third slide, file 4

## Main results

* `Knot.CompanionChain.fourth_run4`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 4 of the stretch after the third slide. -/
def fourthSteps4 : List Step := [
  .delete 3 4, .insert 3 1 (vertex 60000000332 383 60000000975),
  .insert 2 2 (vertex 60000000000 0 60000000000), .insert 3 0 (vertex 59999999644 131 59999998954),
  .delete 3 1, .insert 3 4 (vertex 60000000285 (-609) 60000000837), .delete 3 1,
  .insert 3 0 (vertex 60000000359 0 60000001055), .delete 3 5,
  .insert 3 3 (vertex 39000001120 (-261) (-80999999035)), .delete 3 5,
  .insert 3 4 (vertex 59999999122 0 60000000894), .delete 3 5, .delete 3 1, .delete 2 1,
  .insert 3 1 (vertex 39000002212 (-401) (-80999999084)), .delete 3 4,
  .insert 3 0 (vertex 59999999000 0 60000000878), .delete 3 4,
  .insert 2 0 (vertex 60000000000 0 (-60000000000)),
  .insert 3 1 (vertex 59999999000 0 (-59999999586)),
  .insert 3 2 (vertex 39000002414 (-20) (-80999999000)), .delete 3 5,
  .insert 3 2 (vertex 220999999056 (-331) (-80999998925)), .delete 3 5,
  .insert 3 4 (vertex 59999999000 0 (-60000000878)), .delete 3 5, .delete 3 1, .delete 2 1,
  .insert 3 0 (vertex 220999999084 (-401) (-80999998502)), .delete 3 1,
  .insert 3 3 (vertex 59999999000 0 (-60000001000)), .delete 3 4,
  .insert 2 0 (vertex 180000000000 0 (-60000000000)),
  .insert 3 1 (vertex 179999999759 0 (-60000001000)),
  .insert 3 2 (vertex 220999999000 (-20) (-80999998365)), .delete 3 5,
  .insert 3 2 (vertex 220999998715 (-376) 80999998898), .delete 3 5,
  .insert 3 4 (vertex 180000000751 0 (-60000001000)), .delete 3 5, .delete 3 1, .delete 2 1,
  .insert 3 0 (vertex 221000001374 (-137) 81000001178), .delete 3 1,
  .insert 3 3 (vertex 220999998905 614 80999999061), .delete 3 1,
  .insert 3 3 (vertex 220999994416 20 80999998263), .delete 3 1,
  .insert 3 3 (vertex 180000001000 0 (-60000001000)), .delete 3 4,
  .insert 3 1 (vertex 180000000564 826 59999999655),
  .insert 2 0 (vertex 180000000000 0 60000000000), .insert 3 2 (vertex 59999999000 0 60000001000),
  .delete 3 1, .insert 3 3 (vertex 180000000924 383 60000000924), .delete 3 5, .delete 3 1,
  .delete 2 1, .insert 3 0 (vertex 180000001000 0 60000001000)]

/-- The moves of part 4 are checked. -/
theorem fourth_run4 :
    run fourthSteps4 fourth3 =
      some fourth4 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
