/-
Checked moves of the stretch between the first and the second slide, file 6.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.SecondEnds
import Canon.Lemmas.Knot.CompanionChain.SecondStates1

/-!
# Checked moves of the stretch between the first and the second slide, file 6

## Main results

* `Knot.CompanionChain.second_run6`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 6 of the stretch between the first and the second slide. -/
def secondSteps6 : List Step := [
  .delete 3 66, .insert 3 0 (vertex 89160200562 (-64704999173) (-182890190400000)),
  .insert 2 48 (vertex 89160200000 (-64705000000) (-182890190400000)),
  .insert 3 2 (vertex 85166899244 (-747800676) (-1059579761537076)), .delete 3 67,
  .insert 3 0 (vertex 89160200595 (-64704999213) (-182890190273271)), .delete 3 67, .delete 3 1,
  .delete 2 1, .insert 3 0 (vertex 89160200595 (-64704999213) (-182890190273212)), .delete 3 66,
  .insert 3 43 (vertex (-82503500374) (-33369999945) 270235576502605), .delete 3 66, .delete 2 36,
  .delete 3 1, .insert 3 0 (vertex (-82503500374) (-33369999945) 270235576502566), .delete 3 65,
  .insert 3 1 (vertex (-27947149028) (-17255874766) 67491394700000),
  .insert 3 1 (vertex (-9761700530) (-11884500848) (-90000000000)), .delete 3 1,
  .insert 3 37 (vertex 74139298004 25305498321 (-39999997898335)), .delete 3 66, .delete 3 1,
  .delete 2 35, .insert 3 0 (vertex 64069649212 12652749384 (-20010000000001)),
  .insert 3 2 (vertex 53999999229 (-1129) (-19999998871)), .delete 3 66, .delete 3 1, .delete 3 63,
  .insert 3 63 (vertex 74139298152 25305498549 (-39999998212980)), .delete 3 1,
  .insert 3 62 (vertex 11734600549 (-15257200836) 89999994811), .delete 3 64, .delete 3 1,
  .delete 2 53, .insert 3 1 (vertex 74139298152 25305498549 (-39999998212985)), .delete 3 63,
  .insert 3 0 (vertex 11734600549 (-15257200836) 89999994810), .delete 3 63,
  .insert 3 51 (vertex 89160200595 (-64704999214) (-182890190273255)), .delete 3 63, .delete 3 1,
  .delete 2 41, .insert 3 25 (vertex (-75221399045) 22705200298 (-548238889600000)),
  .insert 3 38 (vertex 89160200595 (-64704999214) (-182890190273300)), .delete 3 63,
  .insert 3 26 (vertex (-49645800506) 22018100865 (-910648159836245)), .delete 3 63,
  .insert 3 0 (vertex 22747200371 8305200929 (-89999999981)), .delete 3 63,
  .insert 3 1 (vertex (-2540990700990) 15963590499856 (-358753010900000)),
  .insert 2 21 (vertex (-2540990700000) 15963590500000 (-358753010900000)),
  .insert 3 1 (vertex (-1295318250587) 7992804299190 (-634700585399979)),
  .insert 3 2 (vertex (-49645800137) 22018100991 (-910648159831560)), .delete 3 65, .delete 3 1,
  .delete 3 62, .insert 3 62 (vertex 22747200371 8305200928 (-89999999981)), .delete 3 63,
  .insert 3 4 (vertex (-100796999029) 23392299761 (-185829619291776)), .delete 3 63, .delete 3 62,
  .delete 2 1, .insert 3 2 (vertex (-105723400928) 17359000372 (-278804278650000)),
  .insert 3 61 (vertex (-405821213016) 2015917075852 (-207445043249914)),
  .insert 3 45 (vertex 50631700418 50098300909 210802672250000),
  .insert 3 20 (vertex (-710845425994) 4008441850111 (-229060467199976)),
  .insert 3 0 (vertex (-1320893850917) 7993491399603 (-272291315100024)),
  .insert 3 4 (vertex (-100796999374) 23392299220 (-185829619281396)), .delete 3 67, .delete 3 1,
  .delete 3 64, .insert 3 0 (vertex (-100797000592) 23392299196 (-185829619284814)), .delete 3 1,
  .delete 3 0, .delete 3 62, .insert 3 0 (vertex (-100797000932) 23392300363 (-185829619310743)),
  .delete 3 1, .delete 3 0, .delete 3 60,
  .insert 3 0 (vertex (-100796999003) 23392300072 (-185829619300000)), .delete 3 1,
  .insert 3 44 (vertex 27007000951 5784299671 (-661179904737976)), .delete 3 61,
  .insert 3 60 (vertex 97420900433 82668299089 421515344243693), .delete 3 61, .delete 3 1,
  .delete 2 38, .insert 3 1 (vertex 27007000951 5784299671 (-661179904737942)), .delete 3 60,
  .insert 3 59 (vertex 97420900986 82668300118 421515344408703), .delete 3 1, .delete 3 58,
  .insert 3 29 (vertex (-82503499280) (-33369999411) 270235572422343), .delete 3 59,
  .insert 3 58 (vertex (-119328599929) 769 (-971210994135037)), .delete 3 59, .delete 3 1,
  .delete 2 23, .insert 3 1 (vertex (-82503499280) (-33369999411) 270235572421638), .delete 3 58,
  .insert 3 0 (vertex (-119328599929) 769 (-971210994134495)), .delete 3 58,
  .insert 3 8 (vertex 26517500160 (-60199299414) 517499030885248), .delete 3 58,
  .insert 3 0 (vertex 181279599256 (-166423099332) 89999999998), .delete 3 58,
  .insert 3 1 (vertex 57538899352 (-62701600762) 37088351400000),
  .insert 2 5 (vertex 57538900000 (-62701600000) 37088351400000),
  .insert 3 2 (vertex 26517500160 (-60199299414) 517499030885315), .delete 3 59,
  .insert 3 2 (vertex 3884600267 (-15624600964) (-89999999911)), .delete 3 59,
  .insert 3 58 (vertex 57538899352 (-62701600762) 37088351399975), .delete 3 59, .delete 3 1,
  .delete 2 1, .insert 3 21 (vertex (-243364599827) (-36993900985) (-90000000021)), .delete 3 58,
  .insert 3 57 (vertex (-13206699251) (-6390699338) 90000001694), .delete 3 58, .delete 2 16,
  .delete 3 1, .insert 3 20 (vertex 74139297384 25305499888 39999997616948), .delete 3 57,
  .insert 3 56 (vertex 38199999680 38199999053 15000000281), .delete 3 57, .delete 3 1,
  .delete 2 15, .insert 3 1 (vertex 74139297384 25305499888 39999997616958), .delete 3 56,
  .insert 3 55 (vertex 38199998827 38199999655 14999998900), .delete 3 1, .delete 3 54,
  .insert 1 2 (vertex 53898900000 0 (-68498400000)),
  .insert 1 1 (vertex 53919000000 0 (-68495200000)),
  .insert 1 1 (vertex 53959200000 0 (-68488900000)),
  .insert 1 1 (vertex 52966000000 (-1043000000) (-62126200000)),
  .insert 1 6 (vertex 53546600000 (-536800000) 778608800000), .delete 1 1,
  .insert 3 48 (vertex 11734600952 (-15257200307) 89999995972)]

/-- The moves of part 6 are checked. -/
theorem second_run6 :
    run secondSteps6 second5 =
      some second6 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
