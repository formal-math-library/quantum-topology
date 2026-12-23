/-
Equations of the tree of Piccirillo's knot, part 16.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer106
import Canon.Lemmas.Knot.PiccirilloCycle.Layer107
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 16

The checks of Lee's equation for generators of node 107.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `23` to `29` of node 107. -/
theorem equations107_from23 :
    (List.range' 23 7).all (equationOK layer107 layer71 layer106 14 496) = true := by
  decide +kernel

/-- Lee's equation at the generators `30` to `36` of node 107. -/
theorem equations107_from30 :
    (List.range' 30 7).all (equationOK layer107 layer71 layer106 14 496) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
