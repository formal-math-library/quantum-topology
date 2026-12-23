/-
Equations of the tree of Piccirillo's knot, part 5.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer62
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 5

The checks of Lee's equation for generators of node 62.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `13` to `15` of node 62. -/
theorem equations62_from13 :
    (List.range' 13 3).all (equationOK layer62 layer32 layer61 13 72) = true := by
  decide +kernel

/-- Lee's equation at the generators `16` to `19` of node 62. -/
theorem equations62_from16 :
    (List.range' 16 4).all (equationOK layer62 layer32 layer61 13 72) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
