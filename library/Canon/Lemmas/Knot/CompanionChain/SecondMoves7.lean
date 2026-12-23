/-
Checked moves of the stretch between the first and the second slide, file 7.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.SecondEnds
import Canon.Lemmas.Knot.CompanionChain.SecondStates1

/-!
# Checked moves of the stretch between the first and the second slide, file 7

## Main results

* `Knot.CompanionChain.second_run7`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 7 of the stretch between the first and the second slide. -/
def secondSteps7 : List Step := [
  .delete 3 55, .delete 3 1, .delete 2 43,
  .insert 3 0 (vertex 11734600952 (-15257200307) 89999995971), .delete 3 54, .delete 1 4,
  .delete 1 5, .delete 1 0, .delete 1 3,
  .insert 3 19 (vertex (-6692700956) 32078699708 (-270000000000)), .delete 3 54,
  .insert 3 53 (vertex 86504099502 58621200853 803596078273291), .delete 3 54, .delete 3 1,
  .delete 2 14, .insert 3 0 (vertex 86504099502 58621200853 803596078273233), .delete 3 53,
  .insert 3 16 (vertex 51928300798 50728400603 270000000000), .delete 3 53,
  .insert 3 52 (vertex 51928300645 50728399236 (-270000000000)), .delete 3 53, .delete 3 1,
  .delete 2 12, .insert 3 39 (vertex 86504099502 58621200853 803596078273174), .delete 3 52,
  .delete 3 51, .delete 2 32, .insert 3 1 (vertex 86504099502 58621200853 803596078273114),
  .delete 3 51, .insert 3 46 (vertex 22747200372 8305200935 (-90000000137)), .delete 3 51,
  .delete 3 50, .delete 2 38, .insert 3 0 (vertex 38199998900 38200000040 14999998848),
  .delete 3 50, .insert 1 2 (vertex 112929400000 (-525500000) 17446800000), .delete 1 1,
  .insert 1 1 (vertex 53953500000 (-32000000) (-17954000000)),
  .insert 1 1 (vertex 19700100000 (-23201500000) 58213300000),
  .insert 1 1 (vertex 20068700000 (-23079800000) 55891400000),
  .insert 3 46 (vertex 38200000488 (-38200001130) (-15000000654)), .delete 3 50,
  .insert 3 49 (vertex 11734600700 (-15257200714) 89999993862), .delete 3 50, .delete 3 1,
  .delete 2 39, .insert 3 3 (vertex 15149999661 (-28650000910) (-11249999762)),
  .insert 3 49 (vertex 32437500262 (-35812499173) (-14062500498)),
  .insert 3 49 (vertex 37372955495 (-37483036925) (-11718750316)),
  .insert 3 0 (vertex 24967300532 (-26728599155) 37499999950),
  .insert 3 7 (vertex (-7899999806) (-19099999915) (-7499999023)),
  .insert 3 48 (vertex 36545912723 (-36766074037) (-8437500154)),
  .insert 3 0 (vertex 34891825856 (-35332149494) (-1874999895)),
  .insert 3 0 (vertex 31583650953 (-32464299763) 11250000188),
  .insert 3 4 (vertex 38199998863 (-38200000239) (-14999999093)), .delete 3 1, .delete 3 0,
  .delete 3 54, .insert 3 0 (vertex 38199999117 (-38199998953) (-14999999031)), .delete 3 1,
  .delete 3 0, .delete 3 52, .insert 3 0 (vertex 38200000830 (-38199999397) (-15000000571)),
  .delete 3 1, .delete 3 0, .delete 3 50,
  .insert 3 0 (vertex 38200001171 (-38200000838) (-15000001167)), .delete 3 1, .delete 3 0,
  .delete 3 48, .insert 3 1 (vertex 38200000909 (-38200000408) (-14999999139)), .delete 3 49,
  .delete 3 1, .delete 3 46, .delete 1 3, .delete 1 0, .delete 1 0,
  .insert 3 17 (vertex 93244900474 (-42148899594) (-627179418908349)), .delete 3 47, .delete 3 1,
  .delete 2 16, .insert 3 0 (vertex 93244900474 (-42148899594) (-627179418907137)), .delete 3 46,
  .insert 3 20 (vertex 89160200595 (-64704999213) (-182890190273243)), .delete 3 46, .delete 3 45,
  .delete 2 14, .insert 3 1 (vertex 89160200595 (-64704999213) (-182890190273186)), .delete 3 45,
  .insert 3 11 (vertex 11734601404 (-15257201376) 89999990981), .delete 3 45,
  .insert 3 44 (vertex 35559400897 (-46233900442) (-269999999951)), .delete 3 45, .delete 3 1,
  .delete 2 9, .insert 3 34 (vertex 40284901973 (-89128000368) 840616310529499), .delete 3 44,
  .insert 3 0 (vertex 110269200761 (-66283199352) 125352804500000),
  .insert 2 29 (vertex 110269200000 (-66283200000) 125352804500000),
  .insert 3 2 (vertex 40284901973 (-89128000368) 840616310529407), .delete 3 45,
  .insert 3 0 (vertex 110269200481 (-66283199349) 125352804047211), .delete 3 45, .delete 3 1,
  .delete 2 1, .insert 3 0 (vertex 110269200481 (-66283199349) 125352804047451), .delete 3 44,
  .insert 1 1 (vertex 20420200000 (-22844400000) 54630500000),
  .insert 1 1 (vertex 38694100000 (-38748600000) (-19766400000)),
  .insert 3 11 (vertex 35559400896 (-46233900443) (-269999999998)), .delete 3 44, .delete 3 1,
  .delete 2 10, .insert 3 1 (vertex 38200001007 (-38200000032) (-14999999197)), .delete 3 43,
  .delete 1 3, .insert 3 13 (vertex (-119328599929) 769 (-971210994133483)), .delete 3 43,
  .insert 3 42 (vertex 86504099502 58621200853 803596078273053), .delete 3 43, .delete 3 1,
  .delete 2 11, .insert 3 1 (vertex (-119328599929) 769 (-971210994133008)), .delete 3 42,
  .insert 3 0 (vertex 86504099502 58621200853 803596078272992), .delete 3 42,
  .insert 3 11 (vertex (-42553299307) (-721) (-1906486693000000)), .delete 3 42,
  .insert 2 8 (vertex 6275800000 12192100000 (-255888120500000)),
  .insert 3 0 (vertex 6275799527 12192100194 (-255888125323716)), .delete 2 1, .delete 3 1,
  .insert 3 0 (vertex 6275799919 12192100034 (-255888124938134)), .delete 3 42,
  .insert 3 5 (vertex 28414600689 28389199275 270000000002), .delete 3 42,
  .insert 3 41 (vertex 51928300798 50728400603 270000000994), .delete 3 42, .delete 3 1,
  .delete 2 2, .insert 3 10 (vertex 89160200427 (-64704999092) (-182890190273575)), .delete 3 41,
  .insert 3 40 (vertex 110269200173 (-66283199019) 125352804000907), .delete 3 41, .delete 3 1,
  .delete 2 5, .insert 3 1 (vertex 89160200427 (-64704999092) (-182890190273534)), .delete 3 40,
  .insert 3 0 (vertex 110269200173 (-66283199019) 125352804000815), .delete 3 40,
  .insert 3 16 (vertex (-2540990700990) 15963590499857 (-358753010900000)), .delete 3 40,
  .insert 3 39 (vertex 38199998992 38200000025 14999998860), .delete 3 40, .delete 3 1,
  .delete 2 13, .insert 3 20 (vertex 9376799217 9368400622 (-89999999990)), .delete 3 39,
  .insert 3 38 (vertex 51928300992 50728400123 270000009742), .delete 3 39, .delete 2 17,
  .delete 3 1, .insert 3 1 (vertex 9376799217 9368400622 (-89999999989)), .delete 3 38,
  .insert 3 0 (vertex 51928300992 50728400123 270000009741), .delete 3 38,
  .insert 3 3 (vertex 7682031145 8459186505 (-32895190809375)),
  .insert 3 37 (vertex 51595865624 50405275623 267187500021),
  .insert 3 1 (vertex 19931567064 19627619623 (-703125155)),
  .insert 3 0 (vertex 30486333665 29886838373 88593749845),
  .insert 3 2 (vertex 9376800472 9368400882 (-90000000078)), .delete 3 1]

/-- The moves of part 7 are checked. -/
theorem second_run7 :
    run secondSteps7 second6 =
      some second7 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
