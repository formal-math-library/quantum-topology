/-
Equations of the tree of Piccirillo's knot, part 3.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer62
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 3

The checks of Lee's equation for generators of the nodes
61, 62.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `0` to `46` of node 61. -/
theorem equations61_from0 :
    (List.range' 0 47).all (equationOK layer61 layer53 layer60 9 10) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `3` of node 62. -/
theorem equations62_from0 :
    (List.range' 0 4).all (equationOK layer62 layer32 layer61 13 72) = true := by
  decide +kernel

/-- Lee's equation at the generators `4` to `5` of node 62. -/
theorem equations62_from4 :
    (List.range' 4 2).all (equationOK layer62 layer32 layer61 13 72) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
