/-
Equations of the tree of Piccirillo's knot, part 8.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer62
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 8

The checks of Lee's equation for generators of the nodes
62, 104, 105.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `30` to `32` of node 62. -/
theorem equations62_from30 :
    (List.range' 30 3).all (equationOK layer62 layer32 layer61 13 72) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `49` of node 104. -/
theorem equations104_from0 :
    (List.range' 0 50).all (equationOK layer104 layer92 layer103 7 24) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `31` of node 105. -/
theorem equations105_from0 :
    (List.range' 0 32).all (equationOK layer105 layer89 layer104 10 52) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
