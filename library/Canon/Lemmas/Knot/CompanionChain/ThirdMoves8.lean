/-
Checked moves of the stretch between the second and the third slide, file 8.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.ThirdEnds
import Canon.Lemmas.Knot.CompanionChain.ThirdStates1

/-!
# Checked moves of the stretch between the second and the third slide, file 8

## Main results

* `Knot.CompanionChain.third_run8`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 8 of the stretch between the second and the third slide. -/
def thirdSteps8 : List Step := [
  .delete 1 132, .insert 1 1 (vertex 27338600000 72565900000 804229300000), .delete 1 1,
  .insert 1 0 (vertex 27341900000 72568900000 (-965075200000)), .delete 1 1,
  .insert 1 1 (vertex 27364700000 72591200000 (-2408666800000)), .delete 1 1,
  .insert 1 1 (vertex 27398700000 72624600000 (-2629829900000)), .delete 1 1,
  .insert 1 0 (vertex 27414600000 72640200000 (-2223694100000)), .delete 1 1,
  .insert 1 0 (vertex 27426800000 72652200000 (-1524014600000)), .delete 1 1,
  .insert 1 0 (vertex 27433900000 72659000000 (-627298900000)), .delete 1 1,
  .insert 1 1 (vertex 81406100000 109011300000 (-616614679100000)), .delete 1 1,
  .insert 1 2 (vertex 804208100000 1538867700000 2747676162504600000), .delete 1 1,
  .insert 1 0 (vertex 84026700000 122334200000 (-1449607255400000)), .delete 1 1,
  .insert 1 0 (vertex 81744200000 109678000000 (-652929653800000)), .delete 1 1,
  .insert 1 0 (vertex 27161400000 72921000000 (-579045100000)), .delete 1 1,
  .insert 1 0 (vertex 27155300000 72914600000 (-1371211000000)), .delete 1 1,
  .insert 1 0 (vertex 27144600000 72903600000 (-1986446400000)), .delete 1 1,
  .insert 1 0 (vertex 27130800000 72889500000 (-2344328500000)), .delete 1 1,
  .insert 1 0 (vertex 27115600000 72874100000 (-2396603400000)), .delete 1 1,
  .insert 1 0 (vertex 27101200000 72859400000 (-2135228800000)), .delete 1 1,
  .insert 1 0 (vertex 27089300000 72847200000 (-1600416300000)), .delete 1 1,
  .insert 1 0 (vertex 27081500000 72839100000 (-856504200000)), .delete 1 1,
  .insert 1 0 (vertex 27078900000 72836200000 804229300000), .delete 1 1,
  .insert 1 2 (vertex 27217800000 72697400000 (-482537600000)), .delete 1 132,
  .insert 1 1 (vertex 27356700000 72558500000 804229300000), .delete 1 1,
  .insert 1 2 (vertex 27379800000 72580800000 (-2135228800000)), .delete 1 1,
  .insert 1 0 (vertex 27394500000 72595200000 (-2396603400000)), .delete 1 1,
  .insert 1 0 (vertex 27409900000 72610400000 (-2344328500000)), .delete 1 1,
  .insert 1 0 (vertex 27424000000 72624200000 (-1986446400000)), .delete 1 1,
  .insert 1 0 (vertex 27435000000 72634800000 (-1371211000000)), .delete 1 1,
  .insert 1 0 (vertex 27441400000 72641000000 (-579045100000)), .delete 1 1,
  .insert 1 2 (vertex 47677491600000 (-83887882400000) 69341844532786600000), .delete 1 1,
  .insert 1 1 (vertex (-5218500000) (-7399300000) (-5215204833646200000)), .delete 1 1,
  .insert 1 0 (vertex 1566400000 64917000000 98819677100000), .delete 1 1,
  .insert 1 0 (vertex 17827300000 67463900000 55439547800000), .delete 1 1,
  .insert 1 0 (vertex 27048300000 72909700000 804229300000), .delete 1 1,
  .insert 1 0 (vertex 27048200000 72909400000 804229300000), .delete 1 1,
  .insert 1 2 (vertex 27239000000 72718600000 (-482537600000)), .delete 1 132,
  .insert 1 1 (vertex 27429800000 72527800000 804229300000), .delete 1 1,
  .insert 1 0 (vertex 27430100000 72527900000 804229300000), .delete 1 1,
  .insert 1 1 (vertex 40674200000 71042400000 (-5512992000000)), .delete 1 1,
  .insert 1 0 (vertex (-30337900000) (-29823300000) (-13268348145000000)), .delete 1 1,
  .insert 1 2 (vertex 27452100000 72600800000 (-1005286600000)), .delete 1 1,
  .insert 1 0 (vertex 27444000000 72592900000 (-1475760800000)), .delete 1 1,
  .insert 1 0 (vertex 27433400000 72582600000 (-1753219900000)), .delete 1 1,
  .insert 1 0 (vertex 27421700000 72571200000 (-1797452500000)), .delete 1 1,
  .insert 1 0 (vertex 27410500000 72560300000 (-1608458600000)), .delete 1 1,
  .insert 1 1 (vertex 27395100000 72545500000 (-647404600000)), .delete 1 1,
  .insert 1 0 (vertex 27392900000 72543500000 804229300000), .delete 1 1,
  .insert 1 0 (vertex 27228400000 72708000000 (-482537600000)), .delete 1 1,
  .insert 1 1 (vertex 27063900000 72872400000 804229300000), .delete 1 1,
  .insert 1 0 (vertex 27065900000 72874700000 (-647404600000)), .delete 1 1,
  .insert 1 0 (vertex 27071700000 72880800000 (-1206344000000)), .delete 1 1,
  .insert 1 0 (vertex 27080700000 72890100000 (-1608458600000)), .delete 1 1,
  .insert 1 0 (vertex 27091600000 72901300000 (-1797452500000)), .delete 1 1,
  .insert 1 0 (vertex 27103000000 72912900000 (-1753219900000)), .delete 1 1,
  .insert 1 0 (vertex 27113300000 72923500000 (-1475760800000)), .delete 1 1,
  .insert 1 0 (vertex 27121200000 72931700000 (-1005286600000)), .delete 1 1,
  .insert 1 0 (vertex 46027400000 86939100000 (-541302624900000)), .delete 1 1,
  .insert 1 0 (vertex 48446300000 87983600000 (-285597914300000)), .delete 1 1,
  .insert 1 67 (vertex 81824800000 109348400000 (-618621231200000)), .delete 1 1,
  .insert 3 2 (vertex 26963300000 72442801000 270000000000),
  .insert 2 2 (vertex 26963300000 72442800000 270000000000),
  .insert 3 1 (vertex 26963300997 72442799923 81200000000),
  .insert 2 1 (vertex 26963300000 72442800000 81200000000),
  .insert 3 1 (vertex 26963300993 72442799886 (-81200000000))]

/-- The moves of part 8 are checked. -/
theorem third_run8 :
    run thirdSteps8 third7 =
      some third8 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
