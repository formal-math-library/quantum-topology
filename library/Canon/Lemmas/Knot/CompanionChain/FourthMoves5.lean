/-
Checked moves of the stretch after the third slide, file 5.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.FourthEnds
import Canon.Lemmas.Knot.CompanionChain.FourthStates1

/-!
# Checked moves of the stretch after the third slide, file 5

## Main results

* `Knot.CompanionChain.fourth_run5`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 5 of the stretch after the third slide. -/
def fourthSteps5 : List Step := [
  .delete 3 4, .insert 1 41 (vertex 37536000000 (-103500000) (-80000000000)), .delete 1 1,
  .insert 1 50 (vertex 37398000000 (-103500000) (-80000000000)), .delete 1 1,
  .insert 1 2 (vertex (-138000000) (-37260000000) (-10000000000)), .delete 1 1,
  .insert 1 3 (vertex (-138000000) 37260000000 10000000000), .delete 1 1,
  .insert 1 43 (vertex 0 37260000000 10000000000), .delete 1 1,
  .insert 1 3 (vertex 0 (-37260000000) (-10000000000)), .delete 1 1,
  .insert 1 0 (vertex 26358000000 (-26358000000) (-15000000000)), .delete 1 1,
  .insert 1 1 (vertex 37260000000 (-103500000) (-80000000000)), .delete 1 1,
  .insert 1 49 (vertex (-69000000) 37260000000 10000000000), .delete 1 1,
  .insert 1 3 (vertex (-69000000) (-37260000000) (-10000000000)), .delete 1 1,
  .insert 1 0 (vertex 26358000000 (-26427000000) (-15000000000)), .delete 1 1,
  .insert 1 1 (vertex 37329000000 (-103500000) (-80000000000)), .delete 1 1,
  .insert 1 44 (vertex (-36915000000) 0 0), .delete 1 1,
  .insert 1 4 (vertex 37605000000 (-103500000) (-80000000000)), .delete 1 1,
  .insert 1 34 (vertex 37467000000 (-103500000) (-80000000000)), .delete 1 1,
  .insert 1 2 (vertex (-207000000) (-37260000000) (-10000000000)), .delete 1 1,
  .insert 1 3 (vertex (-207000000) 37260000000 10000000000), .delete 1 1,
  .insert 1 47 (vertex (-276000000) (-37260000000) (-10000000000)), .delete 1 1,
  .insert 1 1 (vertex (-36984000000) 0 0), .delete 1 1,
  .insert 1 1 (vertex (-276000000) 37260000000 10000000000), .delete 1 1,
  .insert 1 45 (vertex 26358000000 (-26496000000) (-15000000000)), .delete 1 1,
  .insert 1 47 (vertex 26358000000 26358000000 15000000000), .delete 1 1,
  .insert 1 56 (vertex 26358000000 26427000000 15000000000), .delete 1 1,
  .insert 1 50 (vertex (-345000000) 37260000000 10000000000), .delete 1 1,
  .insert 1 0 (vertex (-26358000000) 26013000000 5000000000), .delete 1 1,
  .insert 1 2 (vertex (-345000000) (-37260000000) (-10000000000)), .delete 1 1,
  .insert 1 39 (vertex 26358000000 (-26565000000) (-15000000000)), .delete 1 1,
  .insert 1 2 (vertex (-37053000000) 0 0), .delete 1 1,
  .insert 1 48 (vertex 26358000000 (-26634000000) (-15000000000)), .delete 1 1,
  .insert 1 3 (vertex (-26358000000) 26082000000 5000000000)]

/-- The moves of part 5 are checked. -/
theorem fourth_run5 :
    run fourthSteps5 fourth4 =
      some fourth5 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
