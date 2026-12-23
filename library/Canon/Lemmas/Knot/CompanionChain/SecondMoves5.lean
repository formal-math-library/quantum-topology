/-
Checked moves of the stretch between the first and the second slide, file 5.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.SecondEnds
import Canon.Lemmas.Knot.CompanionChain.SecondStates1

/-!
# Checked moves of the stretch between the first and the second slide, file 5

## Main results

* `Knot.CompanionChain.second_run5`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 5 of the stretch between the first and the second slide. -/
def secondSteps5 : List Step := [
  .delete 3 81, .insert 3 0 (vertex 27007000953 5784299676 (-661179904726339)), .delete 3 81,
  .delete 3 1, .delete 2 1, .insert 3 0 (vertex 27007000953 5784299676 (-661179904726317)),
  .delete 3 80, .insert 3 76 (vertex 3842499453 17528300837 90000000035), .delete 3 80,
  .insert 3 79 (vertex 11643799763 53116199028 (-270000000050)), .delete 3 80, .delete 3 1,
  .delete 2 65, .insert 3 69 (vertex 40284900551 (-89127999873) 840616317884061), .delete 3 79,
  .delete 3 78, .delete 2 59, .insert 3 1 (vertex 40284900551 (-89127999873) 840616317883632),
  .delete 3 78, .insert 3 31 (vertex (-53999999000) 276 656), .delete 3 78,
  .insert 3 77 (vertex 38200000336 (-38200001096) (-15000000582)), .delete 3 78, .delete 2 28,
  .delete 3 1, .insert 3 0 (vertex 35318750350 (-37006249455) (-14531249238)),
  .insert 3 1 (vertex (-9340624594) (-18503124139) (-7265624694)),
  .insert 3 1 (vertex (-53999998827) 563 (-381)), .delete 3 1, .delete 3 0, .delete 3 76,
  .insert 3 0 (vertex (-54000000693) (-109) (-851)), .delete 3 1,
  .insert 3 76 (vertex 26674999732 (-33425000285) (-13125000920)),
  .insert 3 1 (vertex (-53999999350) 88 869), .delete 3 1,
  .insert 3 41 (vertex 9376799217 9368400622 (-89999999996)), .delete 3 78,
  .insert 3 77 (vertex 28414600689 28389199275 270000000001), .delete 3 78, .delete 2 37,
  .delete 3 1, .insert 3 56 (vertex 86504099428 58621200812 803596078276521), .delete 3 77,
  .delete 3 1, .delete 2 47, .insert 3 0 (vertex 86504099428 58621200812 803596078276476),
  .delete 3 76, .insert 3 33 (vertex (-13206699147) (-6390699479) 90000000915), .delete 3 76,
  .delete 2 29, .delete 3 1, .insert 3 10 (vertex 27007000842 5784299443 (-661179904731348)),
  .delete 3 75, .insert 3 74 (vertex 182630299307 165440699279 (-90000000000)), .delete 3 75,
  .delete 3 1, .delete 2 8, .insert 3 1 (vertex 27007000842 5784299443 (-661179904731269)),
  .delete 3 74, .insert 3 23 (vertex 74139298637 25305499773 39999998265013), .delete 3 74,
  .delete 3 1, .delete 2 19, .insert 3 0 (vertex 74139298637 25305499773 39999998265001),
  .delete 3 73, .insert 3 22 (vertex 26517500572 (-60199300259) 517499040555265), .delete 3 73,
  .delete 3 1, .delete 2 19, .insert 3 0 (vertex 26517500572 (-60199300259) 517499040555269),
  .delete 3 72, .insert 3 37 (vertex 52100699895 (-688299602) (-186058825956867)), .delete 3 72,
  .delete 3 71, .delete 2 31, .insert 3 1 (vertex 52100699895 (-688299602) (-186058825956835)),
  .delete 3 71, .insert 3 16 (vertex 74139298636 25305499773 39999998264244), .delete 3 71,
  .delete 3 70, .delete 2 10, .insert 3 1 (vertex 74139298636 25305499773 39999998264401),
  .delete 3 70, .delete 1 1, .insert 3 68 (vertex 38200000567 38200000661 14999999317),
  .delete 3 70, .insert 3 69 (vertex (-38200000677) 38200000975 5000000136), .delete 3 70,
  .delete 2 58, .delete 3 1, .insert 3 0 (vertex 19100000130 38200000055 12499999010),
  .insert 3 0 (vertex 97 38200000661 9999999256),
  .insert 3 2 (vertex 38199999772 38199999426 14999999144), .delete 3 1, .delete 3 0, .delete 3 68,
  .insert 3 0 (vertex 38199999326 38199999069 15000000281), .delete 3 1,
  .insert 3 57 (vertex 17017599533 (-5730300884) 89999999000), .delete 3 69,
  .insert 3 68 (vertex 11734600761 (-15257199351) 89999999064), .delete 3 69, .delete 3 1,
  .delete 2 51, .insert 3 3 (vertex 74139298001 25305498319 (-39999997896016)), .delete 3 68,
  .insert 3 67 (vertex 17017599534 (-5730300883) 89999999000), .delete 3 68, .delete 3 1,
  .delete 2 1, .insert 3 1 (vertex 74139298001 25305498319 (-39999997896007)), .delete 3 67,
  .insert 3 60 (vertex 97420900633 82668299237 421515344240056), .delete 3 67, .delete 3 1,
  .delete 2 51, .insert 3 0 (vertex 97420900633 82668299237 421515344240112), .delete 3 66,
  .insert 3 59 (vertex 85166899244 (-747800676) (-1059579761536982))]

/-- The moves of part 5 are checked. -/
theorem second_run5 :
    run secondSteps5 second4 =
      some second5 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
