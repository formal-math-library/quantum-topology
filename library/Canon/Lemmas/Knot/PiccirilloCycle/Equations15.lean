/-
Equations of the tree of Piccirillo's knot, part 15.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer106
import Canon.Lemmas.Knot.PiccirilloCycle.Layer107
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 15

The checks of Lee's equation for generators of node 107.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `11` to `15` of node 107. -/
theorem equations107_from11 :
    (List.range' 11 5).all (equationOK layer107 layer71 layer106 14 496) = true := by
  decide +kernel

/-- Lee's equation at the generators `16` to `22` of node 107. -/
theorem equations107_from16 :
    (List.range' 16 7).all (equationOK layer107 layer71 layer106 14 496) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
