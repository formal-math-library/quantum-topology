/-
Equations of the tree of Piccirillo's knot, part 4.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer62
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 4

The checks of Lee's equation for generators of node 62.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `6` to `8` of node 62. -/
theorem equations62_from6 :
    (List.range' 6 3).all (equationOK layer62 layer32 layer61 13 72) = true := by
  decide +kernel

/-- Lee's equation at the generators `9` to `10` of node 62. -/
theorem equations62_from9 :
    (List.range' 9 2).all (equationOK layer62 layer32 layer61 13 72) = true := by
  decide +kernel

/-- Lee's equation at the generators `11` to `12` of node 62. -/
theorem equations62_from11 :
    (List.range' 11 2).all (equationOK layer62 layer32 layer61 13 72) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
