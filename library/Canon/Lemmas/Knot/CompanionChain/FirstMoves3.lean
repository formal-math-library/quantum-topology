/-
Checked moves of the stretch before the first slide, file 3.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.FirstEnds
import Canon.Lemmas.Knot.CompanionChain.FirstStates1

/-!
# Checked moves of the stretch before the first slide, file 3

## Main results

* `Knot.CompanionChain.first_run3`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 3 of the stretch before the first slide. -/
def firstSteps3 : List Step := [
  .insert 3 2 (vertex 189194500000 (-157389400000) 90000000000), .delete 3 78,
  .insert 3 2 (vertex 189194500000 (-157389400000) (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex 85166900000 (-747900000) (-1059578100200000)), .delete 3 78,
  .insert 3 2 (vertex (-13206500000) (-6390800000) (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex (-13206500000) (-6390600000) 90000000000), .delete 3 78,
  .insert 3 2 (vertex (-84814000000) (-26027700000) 379131542100000), .delete 3 78,
  .insert 3 2 (vertex (-243364600000) (-36994100000) 90000000000), .delete 3 78,
  .insert 3 2 (vertex (-243364600000) (-36994100000) (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex (-129899700000) 4351400000 (-695554916200000)), .delete 3 78,
  .insert 3 2 (vertex 11643700000 53116000000 (-270000000000)), .delete 3 78,
  .insert 3 2 (vertex 3842500000 17528500000 (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex 3842400000 17528500000 90000000000), .delete 3 78,
  .insert 3 2 (vertex 97421000000 82668100000 421515292500000), .delete 3 78,
  .insert 3 2 (vertex 182630200000 165440600000 90000000000), .delete 3 78,
  .insert 3 2 (vertex 182630200000 165440600000 (-89999900000)), .delete 3 78,
  .insert 3 2 (vertex 74683700000 67654200000 (-270000100000)), .delete 3 78,
  .insert 3 2 (vertex (-27771200000) 0 (-1899359541000000)), .delete 3 78,
  .insert 3 2 (vertex 35559600000 (-46234000000) (-270000000000)), .delete 3 78,
  .insert 3 2 (vertex 11734700000 (-15257400000) (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex 11734800000 (-15257100000) 90000000000), .delete 3 78,
  .insert 3 2 (vertex 50302100000 (-56995900000) 442174015900000), .delete 3 78,
  .insert 3 2 (vertex 17017500000 (-5730500000) 90000000000), .delete 3 78,
  .insert 3 2 (vertex 17017800000 (-5730300000) (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex 52100700000 (-688200000) (-186057822800000)), .delete 3 78,
  .insert 3 2 (vertex 74139100000 25305400000 (-40000000000000)), .delete 3 78,
  .insert 3 2 (vertex 64069500000 12652900000 (-20040000000000)), .delete 3 78,
  .insert 3 2 (vertex 54001200000 1300000 (-82000000000)), .delete 3 78,
  .insert 3 4 (vertex 54001200000 1300000 82000000000), .delete 3 78,
  .insert 3 2 (vertex 54629300000 791000000 1327500000000), .delete 3 78,
  .insert 3 2 (vertex 55258500000 1581600000 2575000000000), .delete 3 78,
  .insert 3 2 (vertex 56517400000 3163000000 5070000000000), .delete 3 78,
  .insert 3 2 (vertex 59035000000 6326300000 10060000000000), .delete 3 78,
  .insert 3 2 (vertex 74139000000 25305500000 39999654800000), .delete 3 78,
  .insert 3 2 (vertex 22747400000 8305300000 90000000000), .delete 3 78,
  .insert 3 2 (vertex 22747300000 8305400000 (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex (-49645800000) 22018300000 (-910648144000000)), .delete 3 78,
  .insert 3 2 (vertex (-100796900000) 23392100000 (-185829616800000)), .delete 3 78,
  .insert 3 2 (vertex (-103260300000) 20375500000 (-232316949000000)), .delete 3 78,
  .insert 3 2 (vertex (-110649800000) 11325900000 (-371778938000000)), .delete 3 78,
  .insert 3 2 (vertex (-120502400000) (-740900000) (-557728256700000)), .delete 3 78,
  .insert 3 2 (vertex 13343600000 21708000000 (-1467836602200000)), .delete 3 78,
  .insert 3 2 (vertex 196699700000 147836200000 (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex 196699700000 147836200000 90000000000), .delete 3 78,
  .insert 3 2 (vertex 86504000000 58621400000 803596153200000), .delete 3 78,
  .insert 3 2 (vertex (-2208400000) 10586100000 90000000000), .delete 3 78,
  .insert 3 2 (vertex (-2208600000) 10586200000 (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex (-6692900000) 32078600000 (-270000000000)), .delete 3 78,
  .insert 3 2 (vertex (-119328700000) 100000 (-971209777200000)), .delete 3 78,
  .insert 3 2 (vertex (-236525800000) (-68214700000) (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex (-236525800000) (-68214700000) 90000000000), .delete 3 78,
  .insert 3 2 (vertex (-82503600000) (-33370000000) 270235119400000), .delete 3 78,
  .insert 3 2 (vertex (-9761800000) (-11884300000) 90000000000), .delete 3 78,
  .insert 3 2 (vertex (-9761500000) (-11884500000) (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex 93245000000 (-42148800000) (-627178823800000)), .delete 3 78,
  .insert 3 2 (vertex 181279500000 (-166422900000) (-90000000000)), .delete 3 78,
  .insert 3 2 (vertex 181279500000 (-166423000000) 90000000000), .delete 3 78,
  .insert 3 2 (vertex 26517600000 (-60199400000) 517498156100000), .delete 3 78,
  .insert 3 2 (vertex 3884700000 (-15624800000) 90000000000), .delete 3 78]

/-- The moves of part 3 are checked. -/
theorem first_run3 :
    run firstSteps3 first2 =
      some first3 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
