/-
Checked moves of the stretch between the first and the second slide, file 1.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.SecondEnds
import Canon.Lemmas.Knot.CompanionChain.SecondStates1

/-!
# Checked moves of the stretch between the first and the second slide, file 1

## Main results

* `Knot.CompanionChain.second_run1`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 1 of the stretch between the first and the second slide. -/
def secondSteps1 : List Step := [
  .insert 3 55 (vertex (-4181349150) 2094700527 (-262531526475000)), .delete 3 87,
  .insert 3 0 (vertex 5987261505 7549974899 (-65700381618750)), .delete 3 87,
  .insert 3 0 (vertex 8529416581 8913793456 (-16492595404687)), .delete 3 87,
  .insert 3 0 (vertex 9376799217 9368400622 (-90000000000)), .delete 3 87,
  .insert 3 0 (vertex 9376800707 9368399293 90000000000), .delete 3 87,
  .insert 3 0 (vertex 28414600689 28389199275 270000000002), .delete 3 87,
  .insert 3 0 (vertex 109521795711 81651097419 1162144331767834), .delete 3 87,
  .insert 3 0 (vertex 51928300810 50728400587 270000000399), .delete 3 87,
  .insert 3 0 (vertex 175988399272 171921899314 89999999597), .delete 3 87,
  .insert 3 0 (vertex 175988399271 171921899316 (-89999999597)), .delete 3 87,
  .insert 3 0 (vertex 51928300651 50728399241 (-269999999974)), .delete 3 87,
  .insert 3 0 (vertex (-42553299075) (-379) (-1906486693000000)), .delete 3 87,
  .insert 3 0 (vertex 11771499999 (-47347301000) (-269999999913)), .delete 3 87,
  .insert 3 0 (vertex 3884600267 (-15624600964) (-89999999910)), .delete 3 87,
  .insert 3 0 (vertex 3884600470 (-15624600882) 90000000000), .delete 3 87,
  .insert 3 0 (vertex 26517500572 (-60199300259) 517499040555571), .delete 3 87,
  .insert 3 0 (vertex 181279599256 (-166423099332) 90000000000), .delete 3 87,
  .insert 3 0 (vertex 181279599438 (-166423099173) (-90000000000)), .delete 3 87,
  .insert 3 0 (vertex 93244900474 (-42148899594) (-627179418909196)), .delete 3 87,
  .insert 3 0 (vertex (-9761699028) (-11884499766) (-90000000000)), .delete 3 87,
  .insert 3 0 (vertex (-9761700283) (-11884499041) 90000000000), .delete 3 87,
  .insert 3 0 (vertex (-82503500373) (-33369999945) 270235576503093), .delete 3 87,
  .insert 3 0 (vertex (-236525999034) (-68214799742) 90000000000), .delete 3 87,
  .insert 3 0 (vertex (-236525999126) (-68214799514) (-90000000000)), .delete 3 87,
  .insert 3 0 (vertex (-119328600259) 447 (-971210996074959)), .delete 3 87,
  .insert 3 0 (vertex (-6692700956) 32078699708 (-270000000005)), .delete 3 87,
  .insert 3 0 (vertex (-2208600223) 10586000975 (-89999999939)), .delete 3 87,
  .insert 3 0 (vertex (-2208599130) 10586000494 90000000000), .delete 3 87,
  .insert 3 0 (vertex 86504099428 58621200812 803596078276566), .delete 3 87,
  .insert 3 0 (vertex 196699899210 147836299386 90000000000), .delete 3 87,
  .insert 3 0 (vertex 196699899189 147836299415 (-90000000000)), .delete 3 87,
  .insert 3 0 (vertex 13343699630 21707800907 (-1467836496132797)), .delete 3 87,
  .insert 3 0 (vertex (-120502599007) (-740899883) (-557728256700000)), .delete 3 87,
  .insert 3 0 (vertex (-110649799873) 11325700992 (-371778938000000)), .delete 3 87,
  .insert 3 0 (vertex (-103260200596) 20375649197 (-232316948975000)), .delete 3 87,
  .insert 3 0 (vertex (-100796999546) 23392299110 (-185829619287430)), .delete 3 87,
  .insert 3 0 (vertex (-49645799887) 22018100993 (-910648159820616)), .delete 3 87,
  .insert 3 0 (vertex 22747200371 8305200929 (-90000000000)), .delete 3 87,
  .insert 3 0 (vertex 22747200943 8305200333 89999999999), .delete 3 87,
  .insert 3 0 (vertex 74139298637 25305499776 39999998273896), .delete 3 87,
  .insert 3 0 (vertex 59034825886 6326374536 10060000000000), .delete 3 87,
  .insert 3 0 (vertex 56517412295 3163186521 5070000000001), .delete 3 87,
  .insert 3 0 (vertex 55258705253 1581593675 2575000000001), .delete 3 87,
  .insert 3 0 (vertex 54629352774 790797811 1327500000000), .delete 3 87,
  .insert 3 0 (vertex 54001009983 1267814 81999999999), .delete 3 87,
  .insert 3 76 (vertex 54001009983 1267811 (-81999999999)), .delete 3 87,
  .insert 3 0 (vertex 64069649313 12652750726 (-20040000000000)), .delete 3 87,
  .insert 3 0 (vertex 74139299196 25305499406 (-40000000000000)), .delete 3 87,
  .insert 3 0 (vertex 52100699894 (-688299603) (-186058825959005)), .delete 3 87,
  .insert 3 0 (vertex 17017600987 (-5730299838) (-90000000000)), .delete 3 87,
  .insert 3 0 (vertex 17017599533 (-5730300884) 90000000000), .delete 3 87,
  .insert 3 0 (vertex 50303393423 (-56997591474) 442190164649740), .delete 3 87,
  .insert 3 0 (vertex 11734600761 (-15257199351) 90000000000)]

/-- The moves of part 1 are checked. -/
theorem second_run1 :
    run secondSteps1 (scaleState chainScale secondStart) =
      some second1 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
