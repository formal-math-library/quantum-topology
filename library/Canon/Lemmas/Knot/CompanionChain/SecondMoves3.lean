/-
Checked moves of the stretch between the first and the second slide, file 3.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.SecondEnds
import Canon.Lemmas.Knot.CompanionChain.SecondStates1

/-!
# Checked moves of the stretch between the first and the second slide, file 3

## Main results

* `Knot.CompanionChain.second_run3`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 3 of the stretch between the first and the second slide. -/
def secondSteps3 : List Step := [
  .insert 3 1 (vertex 53999999183 576 20000000749), .delete 3 82,
  .insert 3 2 (vertex 54000000882 (-472) 50000000000),
  .insert 3 81 (vertex 39187499467 35812499889 15312500839),
  .insert 3 1 (vertex 46593749244 17906249767 17656250611),
  .insert 3 2 (vertex 53999999003 (-71) 20000000279), .delete 3 85, .delete 3 1, .delete 3 82,
  .insert 3 1 (vertex 53999999273 (-687) 19999999684), .delete 3 83,
  .insert 3 0 (vertex 47087499278 16712499625 17812499418),
  .insert 3 0 (vertex 40174999153 33424999603 15624999646),
  .insert 3 3 (vertex 53999999713 (-958) 19999999313), .delete 3 85, .delete 3 1, .delete 3 82,
  .insert 3 0 (vertex 54000000685 (-728) 19999999171), .delete 3 1,
  .insert 3 82 (vertex 42150000371 28650000032 16249999072),
  .insert 3 1 (vertex 54000000846 533 20000000150), .delete 3 1,
  .insert 3 83 (vertex 46100000903 19100000395 17500000168),
  .insert 3 1 (vertex 53999999637 932 20000000886), .delete 3 1,
  .insert 3 79 (vertex 33424999938 40175000162 14375000985),
  .insert 3 0 (vertex 28649999680 42149999475 13750000789),
  .insert 3 0 (vertex 19099999614 46099999227 12500000504),
  .insert 3 4 (vertex 38200000517 38200000637 15000000650), .delete 3 88, .delete 3 1,
  .delete 3 85, .insert 3 0 (vertex 38199999674 38199999849 15000000942), .delete 3 1, .delete 3 0,
  .delete 3 83, .insert 3 0 (vertex 38199999376 38199999287 14999999520), .delete 3 1, .delete 3 0,
  .delete 3 81, .insert 3 0 (vertex 596874706 53753124150 10078124563),
  .insert 3 1 (vertex 19398437443 45976562075 12539061596),
  .insert 3 1 (vertex 38200000321 38200000146 14999999056), .delete 3 1, .delete 3 0, .delete 3 81,
  .insert 3 0 (vertex 1193750206 53506250194 10156249041),
  .insert 3 1 (vertex 38200000707 38200000759 15000000283), .delete 3 1,
  .insert 3 82 (vertex 2387500345 53012500909 10312500236),
  .insert 3 1 (vertex 38199999898 38200000081 15000000991), .delete 3 1,
  .insert 3 83 (vertex 4774999903 52025000079 10625000992),
  .insert 3 1 (vertex 38199999733 38199999570 14999999117), .delete 3 1,
  .insert 3 0 (vertex 46099999090 19099999654 17500000229),
  .insert 3 85 (vertex 19099999905 46099999499 12499999140),
  .insert 3 1 (vertex 38200000646 38200000529 14999999366), .delete 3 1,
  .insert 3 80 (vertex (-4774999652) 52024999089 9375000222),
  .insert 3 0 (vertex (-9549999618) 50049999246 8749999466),
  .insert 3 0 (vertex (-19099999688) 46099999502 7499999191),
  .insert 3 4 (vertex (-107) 53999999389 10000000818), .delete 3 90, .delete 3 1, .delete 3 87,
  .insert 3 0 (vertex 30 53999998948 9999999771), .delete 3 1, .delete 3 0, .delete 3 85,
  .insert 3 0 (vertex 116 54000000485 9999999114), .delete 3 1, .delete 3 0, .delete 3 83,
  .insert 3 1 (vertex 63 54000000946 9999999521), .delete 3 84,
  .insert 3 2 (vertex 9549999602 50049999125 11250000274),
  .insert 3 83 (vertex (-35812500267) 39187500810 5312499478),
  .insert 3 1 (vertex (-8953125398) 50296875877 8828125270),
  .insert 3 0 (vertex (-17906250393) 46593750816 7656250424),
  .insert 3 3 (vertex (-21) 54000001067 10000000157), .delete 3 88, .delete 3 1, .delete 3 85,
  .insert 3 0 (vertex (-129) 54000000093 10000000988), .delete 3 1, .delete 3 0, .delete 3 83,
  .insert 3 1 (vertex (-109) 53999999410 10000000831), .delete 3 84,
  .insert 3 0 (vertex (-33425000350) 40175000627 5625000696),
  .insert 3 1 (vertex (-14324999787) 48074999276 8125000656),
  .insert 3 0 (vertex (-28649999903) 42149999495 6250000858),
  .insert 3 3 (vertex (-45) 53999998986 10000000342), .delete 3 87, .delete 3 1, .delete 3 84,
  .insert 3 0 (vertex 130 54000000000 9999999008), .delete 3 1,
  .insert 3 80 (vertex (-42149999636) 28649999972 3749999069),
  .insert 3 0 (vertex (-46099999686) 19099999994 2499999051),
  .insert 3 2 (vertex (-38199999644) 38199999815 4999999073), .delete 3 1, .delete 3 0,
  .delete 3 84, .insert 3 0 (vertex (-38200000582) 38200000685 4999999445), .delete 3 1]

/-- The moves of part 3 are checked. -/
theorem second_run3 :
    run secondSteps3 second2 =
      some second3 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
