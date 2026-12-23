/-
Equations of the tree of Piccirillo's knot, part 6.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer62
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 6

The checks of Lee's equation for generators of node 62.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `20` to `22` of node 62. -/
theorem equations62_from20 :
    (List.range' 20 3).all (equationOK layer62 layer32 layer61 13 72) = true := by
  decide +kernel

/-- Lee's equation at the generators `23` to `23` of node 62. -/
theorem equations62_from23 :
    (List.range' 23 1).all (equationOK layer62 layer32 layer61 13 72) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
