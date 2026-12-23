/-
Checked moves of the stretch between the second and the third slide, file 10.
-/
import Canon.Lemmas.Kirby.DualHandles.StateScale
import Canon.Lemmas.Knot.CompanionChain.ThirdEnds
import Canon.Lemmas.Knot.CompanionChain.ThirdStates2

/-!
# Checked moves of the stretch between the second and the third slide, file 10

## Main results

* `Knot.CompanionChain.third_run10`: checked steps join the states.
-/

open Kirby.DualHandles Knot.PolygonChain

namespace Knot.CompanionChain

/-- The moves of part 10 of the stretch between the second and the third slide. -/
def thirdSteps10 : List Step := [
  .insert 1 2 (vertex 1566300000 64915600000 (-270000000000)),
  .insert 1 1 (vertex 516900000 21422100000 (-90000000000)),
  .insert 1 1 (vertex 516900000 21422100000 90000000000),
  .insert 1 6 (vertex 27239000000 72718600000 270000000000),
  .insert 1 1 (vertex 27239000000 72718600000 80100000000),
  .insert 1 1 (vertex 27239000000 72718600000 (-81400000000)),
  .insert 1 2 (vertex 27310600000 72647000000 (-270000000000)),
  .insert 1 1 (vertex 27310600000 72647000000 (-90000000000)),
  .insert 1 1 (vertex 27310600000 72647000000 90000000000),
  .insert 1 1 (vertex 27310600000 72647000000 270000000000),
  .insert 1 4 (vertex 38607700000 70718700000 270000000000),
  .insert 1 1 (vertex 117922000000 216000700000 90000000000),
  .insert 1 1 (vertex 117922000000 216000700000 (-90000000000)),
  .insert 1 12 (vertex 27394100000 72544600000 (-270000000000)),
  .insert 1 1 (vertex (-22605900000) 22544600000 (-90000000000)),
  .insert 1 1 (vertex (-22605900000) 22544600000 90000000000),
  .insert 1 2 (vertex 27290100000 72646300000 270000000000),
  .insert 1 1 (vertex 27290100000 72646300000 90000000000),
  .insert 1 1 (vertex 27290100000 72646300000 (-90000000000)),
  .insert 1 1 (vertex 27290100000 72646300000 (-270000000000)),
  .insert 1 2 (vertex 27228400000 72708000000 (-270000000000)),
  .insert 1 1 (vertex 27228400000 72708000000 (-81600000000)),
  .insert 1 1 (vertex 27228400000 72708000000 80300000000),
  .insert 1 3 (vertex 27065000000 72873700000 270000000000),
  .insert 1 1 (vertex 2065000000 47873700000 90000000000),
  .insert 1 1 (vertex 2065000000 47873700000 (-90000000000)),
  .insert 1 1 (vertex 27065000000 72873700000 (-270000000000)),
  .insert 1 10 (vertex 39508000000 82094200000 (-270000000000)),
  .insert 1 1 (vertex 106771000000 221860900000 (-90000000000)),
  .insert 1 1 (vertex 106771000000 221860900000 90000000000),
  .insert 1 47 (vertex (-4545800000) (-1392700000) 90000000000), .delete 1 1,
  .insert 1 0 (vertex (-4545800000) (-1392700000) (-90000000000)), .delete 1 1,
  .insert 1 129 (vertex 149040000000 196847700000 (-90000000000)), .delete 1 1,
  .insert 1 0 (vertex 149040000000 196847700000 90000000000), .delete 1 1,
  .insert 1 20 (vertex (-22689400000) 22647000000 (-90000000000)), .delete 1 1,
  .insert 1 0 (vertex (-22689400000) 22647000000 90000000000), .delete 1 1,
  .insert 1 23 (vertex (-22709900000) 22646300000 90000000000), .delete 1 1,
  .insert 1 0 (vertex (-22709900000) 22646300000 (-90000000000)), .delete 1 1,
  .insert 1 8 (vertex (-22935000000) 22873700000 90000000000), .delete 1 1,
  .insert 1 0 (vertex (-22935000000) 22873700000 (-90000000000)), .delete 1 1,
  .insert 1 28 (vertex (-22588100000) 22537000000 (-90000000000)), .delete 1 1,
  .insert 1 0 (vertex (-22588100000) 22537000000 90000000000), .delete 1 1,
  .insert 1 3 (vertex (-22699800000) 22646800000 90000000000), .delete 1 1,
  .insert 1 0 (vertex (-22699800000) 22646800000 (-90000000000)), .delete 1 1,
  .insert 1 8 (vertex (-22942600000) 22891500000 90000000000), .delete 1 1,
  .insert 1 0 (vertex (-22942600000) 22891500000 (-90000000000)), .delete 1 1,
  .insert 1 29 (vertex (-22623300000) 22550900000 90000000000), .delete 1 1,
  .insert 1 0 (vertex (-22623300000) 22550900000 (-90000000000)), .delete 1 1,
  .insert 1 37 (vertex (-22912300000) 22819700000 (-90000000000)), .delete 1 1,
  .insert 1 0 (vertex (-22912300000) 22819700000 90000000000), .delete 1 1]

/-- The moves of part 10 are checked. -/
theorem third_run10 :
    run thirdSteps10 third9 =
      some third10 :=
  eq_some_of_shifted (by decide +kernel)

end Knot.CompanionChain
