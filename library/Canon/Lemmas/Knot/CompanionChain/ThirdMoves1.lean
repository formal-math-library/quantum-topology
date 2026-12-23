/-
Checked moves of the stretch between the second and the third slide, file 1.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.ThirdEnds
import Canon.Lemmas.Knot.CompanionChain.ThirdStates1

/-!
# Checked moves of the stretch between the second and the third slide, file 1

## Main results

* `Knot.CompanionChain.third_run1`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 1 of the stretch between the second and the third slide. -/
def thirdSteps1 : List Step := [
  .insert 3 16 (vertex 52723550299 (-4427800953) (-174999999960)), .delete 3 24,
  .insert 3 0 (vertex 53361775985 (-2213899829) (-127500000021)), .delete 3 24,
  .insert 3 0 (vertex 53680887530 (-1106949002) (-103750000047)), .delete 3 24,
  .insert 3 0 (vertex 53840442781 (-553474751) (-91874999999)), .delete 3 24,
  .insert 3 0 (vertex 53920221426 (-276738392) (-85937499952)), .delete 3 24,
  .insert 3 0 (vertex 53973128142 (-93217475) (-81999999981)), .delete 3 24,
  .insert 3 13 (vertex 54000001001 (-8) 82000000000), .delete 3 24,
  .insert 3 0 (vertex 54733600898 (-5986599495) 1429437568418393147), .delete 3 24,
  .insert 3 0 (vertex 51928299266 50728399321 20661947579900000), .delete 3 24,
  .insert 3 0 (vertex 176373499175 171522199435 90000000000), .delete 3 24,
  .insert 3 0 (vertex 176373499153 171522199468 (-90000000000)), .delete 3 24,
  .insert 3 0 (vertex 39450699916 (-19327800680) (-5217652821785660397)), .delete 3 24,
  .insert 3 0 (vertex 51447099058 (-8855600335) (-269999999986)), .delete 3 24,
  .insert 3 17 (vertex 54000001000 0 (-80000000007)), .delete 3 1,
  .insert 3 22 (vertex 54000000996 (-92) (-19999999738)), .delete 3 1,
  .insert 3 22 (vertex 38200000746 (-38200000770) (-15000000128)), .delete 3 1,
  .insert 3 22 (vertex (-130) (-54000000000) (-10000000992)), .delete 3 1,
  .insert 3 22 (vertex (-38199999254) (-38199999230) (-5000000128)), .delete 3 1,
  .insert 3 22 (vertex (-53999998919) 0 0), .delete 3 1,
  .insert 3 22 (vertex (-38199999254) 38199999230 5000000128), .delete 3 1,
  .insert 3 22 (vertex (-130) 54000000000 10000000992), .delete 3 1,
  .insert 3 22 (vertex 38200000746 38200000770 15000000128), .delete 3 1,
  .insert 3 22 (vertex 54000000996 92 19999999738), .delete 3 1,
  .insert 3 22 (vertex 54000001000 0 80000000000), .delete 3 1, .delete 3 10, .delete 3 11,
  .insert 3 10 (vertex 54000000641 (-767) (-65000000000)),
  .insert 3 0 (vertex 54000000482 (-876) (-50000000000)),
  .insert 3 3 (vertex 54000000777 (-630) (-79999999991)), .delete 3 24, .delete 3 1, .delete 3 21,
  .insert 3 0 (vertex 53999999545 (-890) (-79999999976)), .delete 3 1, .delete 3 0, .delete 3 19,
  .insert 3 1 (vertex 53999999086 (-405) (-79999999984)), .delete 3 20,
  .insert 3 0 (vertex 53999999086 (-405) (-23750000000)),
  .insert 3 1 (vertex 53999999077 384 (-65937500000)),
  .insert 3 0 (vertex 53999999151 528 (-51875000000)),
  .insert 3 3 (vertex 53999999027 230 (-79999999999)), .delete 3 23, .delete 3 1, .delete 3 20,
  .insert 3 0 (vertex 53999999958 999 (-80000000023)), .delete 3 1, .delete 3 0, .delete 3 18,
  .insert 3 1 (vertex 54000000570 821 (-80000000023)), .delete 3 19,
  .insert 3 0 (vertex 53999999371 777 (-27500000000)),
  .insert 3 1 (vertex 54000000817 577 (-57500000000)),
  .insert 3 0 (vertex 54000000570 821 (-35000000000)),
  .insert 3 3 (vertex 54000000965 262 (-80000000013)), .delete 3 22, .delete 3 1, .delete 3 19,
  .insert 3 0 (vertex 53999999742 (-966) (-79999999976)), .delete 3 1,
  .insert 3 15 (vertex 50050000339 (-9550000259) (-18750000904)),
  .insert 3 0 (vertex 46100000234 (-19100000221) (-17500000947)),
  .insert 3 2 (vertex 54000000152 (-988) (-20000000758)), .delete 3 1, .delete 3 0, .delete 3 19,
  .insert 3 0 (vertex 53999999078 (-387) (-20000000630)), .delete 3 1, .delete 3 0, .delete 3 17,
  .insert 3 2 (vertex 54000000841 (-542) (-50000000000)),
  .insert 3 17 (vertex 39187499317 (-35812499810) (-15312500705)),
  .insert 3 1 (vertex 46593749097 (-17906249661) (-17656250265)),
  .insert 3 1 (vertex 53999999199 598 (-19999999781)), .delete 3 1, .delete 3 0, .delete 3 18,
  .insert 3 1 (vertex 53999999602 917 (-19999999384)), .delete 3 19,
  .insert 3 0 (vertex 40174999368 (-33424999648) (-15624999310)),
  .insert 3 1 (vertex 47087499903 (-16712499831) (-17812499019)),
  .insert 3 1 (vertex 54000000773 634 (-19999999219)), .delete 3 1, .delete 3 0, .delete 3 18,
  .insert 3 0 (vertex 54000000822 (-570) (-20000000188)), .delete 3 1,
  .insert 3 18 (vertex 42150000459 (-28650000074) (-16249999115)),
  .insert 3 1 (vertex 46100000893 (-19100000397) (-17500000211)),
  .insert 3 1 (vertex 53999999640 (-933) (-20000000886)), .delete 3 1,
  .insert 3 15 (vertex 33424999857 (-40174999968) (-14375000989)),
  .insert 3 0 (vertex 28649999614 (-42149999224) (-13750000498)),
  .insert 3 0 (vertex 19099999607 (-46099999187) (-12500000430)),
  .insert 3 4 (vertex 38200000500 (-38200000625) (-15000000671)), .delete 3 24, .delete 3 1,
  .delete 3 21, .insert 3 0 (vertex 38199999301 (-38199999398) (-15000000521)), .delete 3 1,
  .delete 3 0, .delete 3 19, .insert 3 0 (vertex 38199999461 (-38199999346) (-14999999380)),
  .delete 3 1, .delete 3 0, .delete 3 17,
  .insert 3 1 (vertex 38199999877 (-38199999700) (-14999999047)), .delete 3 18,
  .insert 3 0 (vertex 4774999981 (-52024999657) (-10624999061)),
  .insert 3 1 (vertex 21487500115 (-45112499965) (-12812499007)),
  .insert 3 2 (vertex 38200000384 (-38200000215) (-14999999088)), .delete 3 20, .delete 3 1,
  .delete 3 17, .insert 3 0 (vertex 38200000417 (-38200000558) (-15000000764)), .delete 3 1,
  .insert 3 17 (vertex 9550000386 (-50050000775) (-11249999500)),
  .insert 3 1 (vertex 19100000176 (-46100000658) (-12500000732)),
  .insert 3 1 (vertex 38199999461 (-38199999606) (-15000000786)), .delete 3 1,
  .insert 3 15 (vertex (-9549999605) (-50049999094) (-8749999848)),
  .insert 3 0 (vertex (-19099999615) (-46099999230) (-7499999491)),
  .insert 3 2 (vertex (-23) (-53999998937) (-10000000179)), .delete 3 1, .delete 3 0, .delete 3 19,
  .insert 3 0 (vertex 121 (-53999999615) (-9999999073)), .delete 3 1, .delete 3 0, .delete 3 17,
  .insert 3 1 (vertex 123 (-54000000351) (-9999999062)), .delete 3 18,
  .insert 3 0 (vertex (-33424999999) (-40175000301) (-5624999046)),
  .insert 3 1 (vertex (-16712500131) (-47087500573) (-7812499191)),
  .insert 3 2 (vertex 70 (-54000000912) (-9999999467)), .delete 3 20, .delete 3 1, .delete 3 17,
  .insert 3 1 (vertex (-14) (-54000001075) (-10000000104)), .delete 3 18,
  .insert 3 0 (vertex (-28650000388) (-42150000920) (-6250000055)),
  .insert 3 1 (vertex (-130) (-53999999944) (-10000000990)), .delete 3 1,
  .insert 3 18 (vertex (-19100000110) (-46099999952) (-7500000993)),
  .insert 3 1 (vertex (-3) (-53999998919) (-10000000020)), .delete 3 1,
  .insert 3 15 (vertex (-42149999217) (-28649999751) (-3749999430)),
  .insert 3 0 (vertex (-46099999333) (-19099999818) (-2499999278)),
  .insert 3 3 (vertex (-38199999273) (-38199999354) (-4999999562)), .delete 3 22, .delete 3 1,
  .delete 3 19, .insert 3 0 (vertex (-38199999953) (-38200000137) (-4999999010)), .delete 3 1,
  .delete 3 0, .delete 3 17, .insert 3 1 (vertex (-38200000386) (-38200000533) (-4999999208)),
  .delete 3 18, .insert 3 0 (vertex (-50050000480) (-9550000306) (-1249999178)),
  .insert 3 1 (vertex (-44125000789) (-23875000389) (-3124999524))]

/-- The moves of part 1 are checked. -/
theorem third_run1 :
    run thirdSteps1 (scaleState chainScale thirdStart) =
      some third1 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
