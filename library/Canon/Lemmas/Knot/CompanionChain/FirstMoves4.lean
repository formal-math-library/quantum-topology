/-
Checked moves of the stretch before the first slide, file 4.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.FirstEnds
import Canon.Lemmas.Knot.CompanionChain.FirstStates1

/-!
# Checked moves of the stretch before the first slide, file 4

## Main results

* `Knot.CompanionChain.first_run4`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 4 of the stretch before the first slide. -/
def firstSteps4 : List Step := [
  .insert 3 2 (vertex 3884700000 (-15624800000) (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex 11771500000 (-47347500000) (-270000000000)), .delete 3 78,
  .insert 3 2 (vertex (-42553100000) (-100000) (-1906486693000000)), .delete 3 78,
  .insert 3 2 (vertex 51928400000 50728200000 (-270000000000)), .delete 3 78,
  .insert 3 2 (vertex 175988300000 171921800000 (-89999900000)), .delete 3 78,
  .insert 3 2 (vertex 175988300000 171921800000 89999900000), .delete 3 78,
  .insert 3 2 (vertex 51928500000 50728500000 270000100000), .delete 3 78,
  .insert 3 2 (vertex 109520900000 81650600000 1162130076800000), .delete 3 78,
  .insert 3 2 (vertex 28414700000 28389100000 270000000000), .delete 3 78,
  .insert 3 2 (vertex 9376900000 9368300000 90000000000), .delete 3 78,
  .insert 3 2 (vertex 9376600000 9368500000 (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex 8529600000 8913800000 (-16492595400000)), .delete 3 78,
  .insert 3 2 (vertex 5987100000 7549900000 (-65700381600000)), .delete 3 78,
  .insert 3 2 (vertex (-4181200000) 2094800000 (-262531526500000)), .delete 3 78]

/-- The moves of part 4 are checked. -/
theorem first_run4 :
    run firstSteps4 first3 =
      some (scaleState chainScale firstEnd) :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
