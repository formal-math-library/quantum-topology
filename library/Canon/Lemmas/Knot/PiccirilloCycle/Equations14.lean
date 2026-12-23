/-
Equations of the tree of Piccirillo's knot, part 14.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer106
import Canon.Lemmas.Knot.PiccirilloCycle.Layer107
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 14

The checks of Lee's equation for generators of node 107.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `0` to `4` of node 107. -/
theorem equations107_from0 :
    (List.range' 0 5).all (equationOK layer107 layer71 layer106 14 496) = true := by
  decide +kernel

/-- Lee's equation at the generators `5` to `10` of node 107. -/
theorem equations107_from5 :
    (List.range' 5 6).all (equationOK layer107 layer71 layer106 14 496) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
