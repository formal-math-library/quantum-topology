/-
Checked moves of the stretch after the third slide, file 6.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.FourthEnds
import Canon.Lemmas.Knot.CompanionChain.FourthStates1

/-!
# Checked moves of the stretch after the third slide, file 6

## Main results

* `Knot.CompanionChain.fourth_run6`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 6 of the stretch after the third slide. -/
def fourthSteps6 : List Step := [
  .delete 1 1, .insert 1 49 (vertex (-37122000000) 0 0), .delete 1 1,
  .insert 1 2 (vertex 26358000000 26496000000 15000000000), .delete 1 1,
  .insert 1 101 (vertex (-37191000000) 0 0), .delete 1 1,
  .insert 1 50 (vertex (-26358000000) (-26013000000) (-5000000000)), .delete 1 1,
  .insert 1 1 (vertex 26358000000 (-26703000000) (-15000000000)), .delete 1 1,
  .insert 1 42 (vertex (-26358000000) 26151000000 5000000000), .delete 1 1,
  .insert 1 1 (vertex 26358000000 26565000000 15000000000), .delete 1 1,
  .insert 1 47 (vertex (-26358000000) (-26082000000) (-5000000000)), .delete 1 1,
  .insert 1 3 (vertex 26358000000 26634000000 15000000000), .delete 1 1,
  .insert 1 48 (vertex (-26358000000) 26220000000 5000000000), .delete 1 1,
  .insert 1 46 (vertex (-37260000000) 0 0), .delete 1 1,
  .insert 1 55 (vertex (-26358000000) 26289000000 5000000000), .delete 1 1,
  .insert 1 47 (vertex 26358000000 26703000000 15000000000), .delete 1 1,
  .insert 1 46 (vertex (-26358000000) (-26151000000) (-5000000000)), .delete 1 1,
  .insert 1 102 (vertex (-26358000000) (-26220000000) (-5000000000)), .delete 1 1,
  .insert 1 47 (vertex (-26358000000) 26358000000 5000000000), .delete 1 1,
  .insert 1 58 (vertex (-26358000000) (-26289000000) (-5000000000)), .delete 1 1,
  .insert 1 245 (vertex (-26358000000) (-26358000000) (-5000000000)), .delete 1 1,
  .insert 3 0 (vertex 182000000000 0 (-62000000000)), .delete 3 4,
  .insert 3 0 (vertex 58000000000 0 (-62000000000)), .delete 3 4,
  .insert 3 0 (vertex 58000000000 0 62000000000), .delete 3 4,
  .insert 3 0 (vertex 182000000000 0 62000000000), .delete 3 4]

/-- The moves of part 6 are checked. -/
theorem fourth_run6 :
    run fourthSteps6 fourth5 =
      some (scaleState chainScale fourthEnd) :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
