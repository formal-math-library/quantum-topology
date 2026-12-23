/-
Checked moves of the stretch after the third slide, file 3.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.FourthEnds
import Canon.Lemmas.Knot.CompanionChain.FourthStates1

/-!
# Checked moves of the stretch after the third slide, file 3

## Main results

* `Knot.CompanionChain.fourth_run3`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 3 of the stretch after the third slide. -/
def fourthSteps3 : List Step := [
  .insert 1 51 (vertex 54200000000 (-150000000) (-80000000000)), .delete 1 1,
  .insert 1 297 (vertex 54200000000 (-150000000) (-81700000000)),
  .insert 1 59 (vertex 54000000000 (-150000000) (-80000000000)), .delete 1 1,
  .insert 1 0 (vertex 54000000000 (-150000000) (-81900000000)),
  .insert 1 56 (vertex 54100000000 (-150000000) (-80000000000)), .delete 1 1,
  .insert 1 0 (vertex 54100000000 (-150000000) (-81800000000)),
  .insert 1 49 (vertex 54500000000 (-150000000) (-80000000000)), .delete 1 1,
  .insert 1 0 (vertex 54500000000 (-150000000) (-81400000000)),
  .insert 1 33 (vertex 54300000000 (-150000000) (-80000000000)), .delete 1 1,
  .insert 1 301 (vertex 54300000000 (-150000000) (-81600000000)),
  .insert 3 4 (vertex 220999999050 (-312) (-80999999050)), .delete 3 5,
  .insert 3 4 (vertex 39000000970 (-243) (-80999999030)), .delete 3 5, .delete 3 1, .delete 2 2,
  .insert 1 54 (vertex 37536000000 (-103500000) (-20000000000)), .delete 1 1,
  .insert 1 7 (vertex 37536000000 103500000 20000000000), .delete 1 1,
  .insert 1 0 (vertex 37536000000 103500000 80000000000), .delete 1 1,
  .insert 1 41 (vertex 37398000000 (-103500000) (-20000000000)), .delete 1 1,
  .insert 1 7 (vertex 37398000000 103500000 20000000000), .delete 1 1,
  .insert 1 0 (vertex 37398000000 103500000 80000000000), .delete 1 1,
  .insert 1 37 (vertex 37260000000 103500000 80000000000), .delete 1 1,
  .insert 1 0 (vertex 37260000000 103500000 20000000000), .delete 1 1,
  .insert 1 7 (vertex 37260000000 (-103500000) (-20000000000)), .delete 1 1,
  .insert 1 47 (vertex 37329000000 103500000 80000000000), .delete 1 1,
  .insert 1 0 (vertex 37329000000 103500000 20000000000), .delete 1 1,
  .insert 1 7 (vertex 37329000000 (-103500000) (-20000000000)), .delete 1 1,
  .insert 1 40 (vertex 37605000000 103500000 80000000000), .delete 1 1,
  .insert 1 0 (vertex 37605000000 103500000 20000000000), .delete 1 1,
  .insert 1 7 (vertex 37605000000 (-103500000) (-20000000000)), .delete 1 1,
  .insert 1 36 (vertex 37467000000 (-103500000) (-20000000000)), .delete 1 1,
  .insert 1 7 (vertex 37467000000 103500000 20000000000), .delete 1 1,
  .insert 1 0 (vertex 37467000000 103500000 80000000000), .delete 1 1,
  .insert 3 3 (vertex 39000001000 (-20) 80999997586), .delete 3 4,
  .insert 3 0 (vertex 220999999053 (-322) 80999998922)]

/-- The moves of part 3 are checked. -/
theorem fourth_run3 :
    run fourthSteps3 fourth2 =
      some fourth3 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
