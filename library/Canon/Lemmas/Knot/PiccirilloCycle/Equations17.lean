/-
Equations of the tree of Piccirillo's knot, part 17.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer106
import Canon.Lemmas.Knot.PiccirilloCycle.Layer107
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 17

The checks of Lee's equation for generators of node 107.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `37` to `45` of node 107. -/
theorem equations107_from37 :
    (List.range' 37 9).all (equationOK layer107 layer71 layer106 14 496) = true := by
  decide +kernel

/-- Lee's equation at the generators `46` to `50` of node 107. -/
theorem equations107_from46 :
    (List.range' 46 5).all (equationOK layer107 layer71 layer106 14 496) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
