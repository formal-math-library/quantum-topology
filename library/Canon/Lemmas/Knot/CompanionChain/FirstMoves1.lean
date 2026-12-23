/-
Checked moves of the stretch before the first slide, file 1.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.FirstEnds
import Canon.Lemmas.Knot.CompanionChain.FirstStates1

/-!
# Checked moves of the stretch before the first slide, file 1

## Main results

* `Knot.CompanionChain.first_run1`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 1 of the stretch before the first slide. -/
def firstSteps1 : List Step := [
  .insert 3 73 (vertex 74139297038 25305500012 39999997681294), .delete 3 74,
  .insert 3 0 (vertex 24466000953 8350800304 89999999999), .delete 3 74,
  .insert 3 0 (vertex 24466000953 8350800304 (-89999999999)), .delete 3 74,
  .insert 3 0 (vertex 74139299313 25305500726 (-40000000000000)), .delete 3 74,
  .insert 3 0 (vertex 52100699894 (-688299603) (-186058825959005)), .delete 3 74,
  .insert 3 0 (vertex 17017600987 (-5730299838) (-90000000000)), .delete 3 74,
  .insert 3 0 (vertex 17017599533 (-5730300884) 90000000000), .delete 3 74,
  .insert 3 0 (vertex 50303393423 (-56997591474) 442190164649740), .delete 3 74,
  .insert 3 0 (vertex 11734600761 (-15257199351) 90000000000), .delete 3 74,
  .insert 3 0 (vertex 11734600594 (-15257200805) (-89999999893)), .delete 3 74,
  .insert 3 0 (vertex 35559400898 (-46233900440) (-269999999904)), .delete 3 74,
  .insert 3 0 (vertex (-27771498601) 170 (-1899365815867998)), .delete 3 74,
  .insert 3 0 (vertex 74683600728 67654200686 (-270000000354)), .delete 3 74,
  .insert 3 0 (vertex 182630299313 165440699273 (-89999999647)), .delete 3 74,
  .insert 3 0 (vertex 182630299297 165440699289 90000000000), .delete 3 74,
  .insert 3 0 (vertex 97420900633 82668299237 421515344240002), .delete 3 74,
  .insert 3 0 (vertex 3842499453 17528300837 90000000000), .delete 3 74,
  .insert 3 0 (vertex 3842500234 17528300972 (-89999999900)), .delete 3 74,
  .insert 3 0 (vertex 11643799763 53116199028 (-270000000100)), .delete 3 74,
  .insert 3 0 (vertex (-129899700054) 4351300442 (-695555833888038)), .delete 3 74,
  .insert 3 0 (vertex (-243364599827) (-36993900985) (-90000000000)), .delete 3 74,
  .insert 3 0 (vertex (-243364599868) (-36993900991) 90000000000), .delete 3 74,
  .insert 3 0 (vertex (-84813999868) (-26027500991) 379131542100000), .delete 3 74,
  .insert 3 0 (vertex (-13206699147) (-6390699479) 90000000000), .delete 3 74,
  .insert 3 0 (vertex (-13206699141) (-6390700512) (-90000000000)), .delete 3 74,
  .insert 3 0 (vertex 85166900027 (-747800637) (-1059579770008918)), .delete 3 74,
  .insert 3 0 (vertex 189194599253 (-157389499335) (-90000000000)), .delete 3 74,
  .insert 3 0 (vertex 189194599295 (-157389499290) 90000000000), .delete 3 74,
  .insert 3 0 (vertex 40284900551 (-89127999873) 840616317884523), .delete 3 74,
  .insert 3 0 (vertex 800700474 (-19228400880) 90000000000), .delete 3 74,
  .insert 3 0 (vertex 800700954 (-19228400301) (-90000000000)), .delete 3 74,
  .insert 3 0 (vertex (-44855796962) (-19726398969) (-1049856037435837)), .delete 3 74,
  .insert 3 0 (vertex (-4181349150) 2094700527 (-262531526475000)), .delete 3 74,
  .insert 3 0 (vertex 5987261505 7549974899 (-65700381618750)), .delete 3 74,
  .insert 3 0 (vertex 8529416581 8913793456 (-16492595404687)), .delete 3 74,
  .insert 3 0 (vertex 9376799217 9368400622 (-90000000000)), .delete 3 74,
  .insert 3 0 (vertex 9376800707 9368399293 90000000000), .delete 3 74,
  .insert 3 0 (vertex 28414600689 28389199275 270000000002), .delete 3 74,
  .insert 3 0 (vertex 109521795711 81651097419 1162144331767834), .delete 3 74,
  .insert 3 0 (vertex 51928300810 50728400587 270000000399), .delete 3 74,
  .insert 3 0 (vertex 175988399272 171921899314 89999999597), .delete 3 74,
  .insert 3 0 (vertex 175988399271 171921899316 (-89999999597)), .delete 3 74,
  .insert 3 0 (vertex 51928300651 50728399241 (-269999999974)), .delete 3 74,
  .insert 3 0 (vertex (-42553299075) (-379) (-1906486693000000)), .delete 3 74,
  .insert 3 0 (vertex 11771499999 (-47347301000) (-269999999913)), .delete 3 74,
  .insert 3 0 (vertex 3884600267 (-15624600964) (-89999999910)), .delete 3 74,
  .insert 3 0 (vertex 3884600470 (-15624600882) 90000000000), .delete 3 74,
  .insert 3 0 (vertex 26517500572 (-60199300259) 517499040555571), .delete 3 74,
  .insert 3 0 (vertex 181279599256 (-166423099332) 90000000000), .delete 3 74,
  .insert 3 0 (vertex 181279599438 (-166423099173) (-90000000000)), .delete 3 74,
  .insert 3 0 (vertex 93244900474 (-42148899594) (-627179418909196)), .delete 3 74,
  .insert 3 0 (vertex (-9761699028) (-11884499766) (-90000000000)), .delete 3 74,
  .insert 3 0 (vertex (-9761700283) (-11884499041) 90000000000), .delete 3 74,
  .insert 3 0 (vertex (-82503500373) (-33369999945) 270235576503093), .delete 3 74,
  .insert 3 0 (vertex (-236525999034) (-68214799742) 90000000000), .delete 3 74,
  .insert 3 0 (vertex (-236525999126) (-68214799514) (-90000000000)), .delete 3 74,
  .insert 3 0 (vertex (-119328600259) 447 (-971210996074959)), .delete 3 74,
  .insert 3 0 (vertex (-6692700956) 32078699708 (-270000000005)), .delete 3 74,
  .insert 3 0 (vertex (-2208600223) 10586000975 (-89999999939)), .delete 3 74,
  .insert 3 0 (vertex (-2208599130) 10586000494 90000000000)]

/-- The moves of part 1 are checked. -/
theorem first_run1 :
    run firstSteps1 (scaleState chainScale firstStart) =
      some first1 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
