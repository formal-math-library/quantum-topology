/-
Equations of the tree of Piccirillo's knot, part 18.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer106
import Canon.Lemmas.Knot.PiccirilloCycle.Layer107
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 18

The checks of Lee's equation for generators of node 107.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `51` to `54` of node 107. -/
theorem equations107_from51 :
    (List.range' 51 4).all (equationOK layer107 layer71 layer106 14 496) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
