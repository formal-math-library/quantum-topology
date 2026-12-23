/-
Equations of the tree of Piccirillo's knot, part 12.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer106
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 12

The checks of Lee's equation for generators of node 106.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `122` to `151` of node 106. -/
theorem equations106_from122 :
    (List.range' 122 30).all (equationOK layer106 layer82 layer105 11 112) = true := by
  decide +kernel

/-- Lee's equation at the generators `152` to `174` of node 106. -/
theorem equations106_from152 :
    (List.range' 152 23).all (equationOK layer106 layer82 layer105 11 112) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
