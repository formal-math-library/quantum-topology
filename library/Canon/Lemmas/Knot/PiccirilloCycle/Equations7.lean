/-
Equations of the tree of Piccirillo's knot, part 7.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer62
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 7

The checks of Lee's equation for generators of node 62.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `24` to `25` of node 62. -/
theorem equations62_from24 :
    (List.range' 24 2).all (equationOK layer62 layer32 layer61 13 72) = true := by
  decide +kernel

/-- Lee's equation at the generators `26` to `29` of node 62. -/
theorem equations62_from26 :
    (List.range' 26 4).all (equationOK layer62 layer32 layer61 13 72) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
