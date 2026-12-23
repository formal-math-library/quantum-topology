/-
Equations of the tree of Piccirillo's knot, part 20.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer106
import Canon.Lemmas.Knot.PiccirilloCycle.Layer107
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 20

The checks of Lee's equation for generators of node 107.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `55` to `55` of node 107. -/
theorem equations107_from55 :
    (List.range' 55 1).all (equationOK layer107 layer71 layer106 14 496) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
