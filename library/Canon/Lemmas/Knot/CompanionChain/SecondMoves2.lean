/-
Checked moves of the stretch between the first and the second slide, file 2.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.SecondEnds
import Canon.Lemmas.Knot.CompanionChain.SecondStates1

/-!
# Checked moves of the stretch between the first and the second slide, file 2

## Main results

* `Knot.CompanionChain.second_run2`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 2 of the stretch between the first and the second slide. -/
def secondSteps2 : List Step := [
  .delete 3 87, .insert 3 0 (vertex 11734600594 (-15257200805) (-89999999893)), .delete 3 87,
  .insert 3 0 (vertex 35559400898 (-46233900440) (-269999999904)), .delete 3 87,
  .insert 3 0 (vertex (-27771498601) 170 (-1899365815867998)), .delete 3 87,
  .insert 3 0 (vertex 74683600728 67654200686 (-270000000354)), .delete 3 87,
  .insert 3 0 (vertex 182630299313 165440699273 (-89999999647)), .delete 3 87,
  .insert 3 0 (vertex 182630299297 165440699289 90000000000), .delete 3 87,
  .insert 3 0 (vertex 97420900633 82668299237 421515344240002), .delete 3 87,
  .insert 3 0 (vertex 3842499453 17528300837 90000000000), .delete 3 87,
  .insert 3 0 (vertex 3842500234 17528300972 (-89999999900)), .delete 3 87,
  .insert 3 0 (vertex 11643799763 53116199028 (-270000000100)), .delete 3 87,
  .insert 3 0 (vertex (-129899700054) 4351300442 (-695555833888038)), .delete 3 87,
  .insert 3 0 (vertex (-243364599827) (-36993900985) (-90000000000)), .delete 3 87,
  .insert 3 0 (vertex (-243364599868) (-36993900991) 90000000000), .delete 3 87,
  .insert 3 0 (vertex (-84813999868) (-26027500991) 379131542100000), .delete 3 87,
  .insert 3 0 (vertex (-13206699147) (-6390699479) 90000000000), .delete 3 87,
  .insert 3 0 (vertex (-13206699141) (-6390700512) (-90000000000)), .delete 3 87,
  .insert 3 0 (vertex 85166900027 (-747800637) (-1059579770008918)), .delete 3 87,
  .insert 3 0 (vertex 189194599253 (-157389499335) (-90000000000)), .delete 3 87,
  .insert 3 0 (vertex 189194599295 (-157389499290) 90000000000), .delete 3 87,
  .insert 3 0 (vertex 40284900551 (-89127999873) 840616317884523), .delete 3 87,
  .insert 3 0 (vertex 800700474 (-19228400880) 90000000000), .delete 3 87,
  .insert 3 0 (vertex 800700954 (-19228400301) (-90000000000)), .delete 3 87,
  .insert 3 0 (vertex (-44855796962) (-19726398969) (-1049856037435837)), .delete 3 87,
  .insert 3 41 (vertex 54000001000 0 80000000000), .delete 3 1,
  .insert 3 85 (vertex 54000000996 92 19999999738), .delete 3 1,
  .insert 3 85 (vertex 38200000746 38200000770 15000000128), .delete 3 1,
  .insert 3 85 (vertex (-130) 54000000000 10000000992), .delete 3 1,
  .insert 3 85 (vertex (-38199999254) 38199999230 5000000128), .delete 3 1,
  .insert 3 85 (vertex (-53999998919) 0 0), .delete 3 1,
  .insert 3 85 (vertex (-38199999254) (-38199999230) (-5000000128)), .delete 3 1,
  .insert 3 85 (vertex (-130) (-54000000000) (-10000000992)), .delete 3 1,
  .insert 3 85 (vertex 38200000746 (-38200000770) (-15000000128)), .delete 3 1,
  .insert 3 85 (vertex 54000000996 (-92) (-19999999738)), .delete 3 1,
  .insert 3 85 (vertex 54000001000 0 (-80000000000)), .delete 3 1, .delete 3 10, .delete 3 74,
  .insert 3 10 (vertex 54000000348 937 72500000000),
  .insert 3 0 (vertex 53999999784 976 65000000000),
  .insert 3 0 (vertex 53999999920 997 50000000000),
  .insert 3 4 (vertex 54000000801 599 80000000000), .delete 3 88, .delete 3 1, .delete 3 85,
  .insert 3 0 (vertex 53999999652 937 80000000000), .delete 3 1, .delete 3 0, .delete 3 83,
  .insert 3 0 (vertex 53999999002 (-69) 80000000000), .delete 3 1, .delete 3 0, .delete 3 81,
  .insert 3 0 (vertex 53999999002 (-69) 27500000000),
  .insert 3 3 (vertex 64069650684 12652750729 20039999999999),
  .insert 3 82 (vertex 53999999245 (-655) 53750000000),
  .insert 3 1 (vertex 53999999791 (-978) 80000000000), .delete 3 1, .delete 3 0, .delete 3 82,
  .insert 3 0 (vertex 54000000439 (-898) 57500000000),
  .insert 3 0 (vertex 53999999791 (-978) 35000000000),
  .insert 3 2 (vertex 54000000900 (-436) 80000000000), .delete 3 1, .delete 3 0, .delete 3 82,
  .insert 3 0 (vertex 54000000638 770 80000000000), .delete 3 1,
  .insert 3 79 (vertex 46100000573 19100000335 17500000748),
  .insert 3 1 (vertex 53999999659 940 20000000885), .delete 3 1, .delete 3 0, .delete 3 81]

/-- The moves of part 2 are checked. -/
theorem second_run2 :
    run secondSteps2 second1 =
      some second2 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
