/-
Checked moves of the stretch between the first and the second slide, file 4.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.SecondEnds
import Canon.Lemmas.Knot.CompanionChain.SecondStates1

/-!
# Checked moves of the stretch between the first and the second slide, file 4

## Main results

* `Knot.CompanionChain.second_run4`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 4 of the stretch between the first and the second slide. -/
def secondSteps4 : List Step := [
  .delete 3 0, .delete 3 82, .insert 3 2 (vertex (-19099999602) 46099999118 7499999746),
  .insert 3 82 (vertex (-53506250711) 1193750372 156249404),
  .insert 3 1 (vertex (-42026563238) 28948437722 3789063138),
  .insert 3 0 (vertex (-45853125738) 19696875222 2578125638),
  .insert 3 2 (vertex (-38200000623) 38200000499 5000000674), .delete 3 1, .delete 3 0,
  .delete 3 84, .insert 3 0 (vertex (-38199999701) 38199999542 5000000862), .delete 3 1,
  .delete 3 0, .delete 3 82, .insert 3 0 (vertex (-52024999624) 4774999729 625000886),
  .insert 3 1 (vertex (-38199999279) 38199999364 4999999543), .delete 3 1,
  .insert 3 82 (vertex (-53012500769) 2387500241 312500592),
  .insert 3 2 (vertex (-50049999141) 9549999699 1249999587),
  .insert 3 1 (vertex (-38200000770) 38200000752 5000000098), .delete 3 1,
  .insert 3 80 (vertex (-50049999684) (-9549999749) (-1250000915)),
  .insert 3 0 (vertex (-46099999734) (-19099999768) (-2500000936)),
  .insert 3 2 (vertex (-53999999573) 119 (-911)), .delete 3 1, .delete 3 0, .delete 3 85,
  .insert 3 0 (vertex (-54000000744) 94 (-719)), .delete 3 1, .delete 3 0, .delete 3 83,
  .insert 3 1 (vertex (-54000001053) 29 (-225)), .delete 3 84,
  .insert 3 0 (vertex (-42150000901) (-28650000337) (-3750000273)),
  .insert 3 1 (vertex (-48075000919) (-14325000389) (-1874999936)),
  .insert 3 2 (vertex (-54000000970) (-57) 438), .delete 3 86, .delete 3 1, .delete 3 83,
  .insert 3 1 (vertex (-54000000448) (-118) 902), .delete 3 84,
  .insert 3 2 (vertex (-46100000214) 19100000213 2499999047),
  .insert 3 83 (vertex (-50049999954) (-9550000111) (-1249999007)),
  .insert 3 0 (vertex (-46100000384) (-19100000274) (-2499999118)),
  .insert 3 2 (vertex (-53999999457) (-112) 857), .delete 3 1, .delete 3 0, .delete 3 84,
  .insert 3 1 (vertex (-53999999089) (-70) 533), .delete 3 85,
  .insert 3 82 (vertex (-28650000187) (-42150000145) (-6250000972)),
  .insert 3 0 (vertex (-19100000305) (-46100000477) (-7500000824)),
  .insert 3 2 (vertex (-38199999993) (-38199999811) (-5000000983)), .delete 3 1, .delete 3 0,
  .delete 3 84, .insert 3 0 (vertex (-38200000743) (-38200000673) (-5000000374)), .delete 3 1,
  .delete 3 0, .delete 3 82, .insert 3 0 (vertex (-38199999899) (-38200000083) (-4999999009)),
  .delete 3 1, .insert 3 82 (vertex (-19099999904) (-46100000081) (-7499999008)),
  .insert 3 1 (vertex (-38199999234) (-38199999237) (-4999999980)), .delete 3 1,
  .insert 3 81 (vertex 19100000370 (-46100000924) (-12500000092)),
  .insert 3 1 (vertex (-7) (-54000001079) (-10000000055)), .delete 3 1, .delete 3 0, .delete 3 82,
  .insert 3 0 (vertex 38200000577 (-38200000681) (-15000000564)), .delete 3 83,
  .insert 3 0 (vertex 46100000811 (-19100000268) (-17499999480)),
  .insert 3 83 (vertex 53999999664 942 (-19999999343)), .delete 3 1,
  .insert 3 83 (vertex 53999999664 942 (-50000000000)),
  .insert 3 1 (vertex 53999999019 193 (-20000000175)), .delete 3 1,
  .insert 3 82 (vertex 54000000638 770 (-80000000000)), .delete 3 1, .delete 3 0, .delete 3 82,
  .insert 3 46 (vertex 175988399126 171921899174 89999999807), .delete 3 83,
  .insert 3 82 (vertex 51928300648 50728399238 (-269999999984)), .delete 3 83, .delete 3 1,
  .delete 2 11, .insert 3 45 (vertex (-53999999038) 101 586), .delete 3 82,
  .insert 3 81 (vertex (-238) (-54000001174) (-10000000030)), .delete 3 82, .delete 3 1,
  .delete 2 39, .insert 3 1 (vertex (-53999999039) 101 586), .delete 3 81,
  .insert 3 24 (vertex (-119328600259) 447 (-971210996074942)), .delete 3 81, .delete 3 1,
  .delete 2 20, .insert 3 0 (vertex (-119328600259) 447 (-971210996076213)), .delete 3 80,
  .insert 3 44 (vertex (-27771497478) (-642) (-1899365782885138)), .delete 3 80,
  .insert 3 0 (vertex 27007000943 5784299667 (-661179904900000)),
  .insert 2 39 (vertex 27007000000 5784300000 (-661179904900000)),
  .insert 3 2 (vertex (-27771497478) (-642) (-1899365782884449))]

/-- The moves of part 4 are checked. -/
theorem second_run4 :
    run secondSteps4 second3 =
      some second4 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
