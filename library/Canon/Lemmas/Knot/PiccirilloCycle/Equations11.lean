/-
Equations of the tree of Piccirillo's knot, part 11.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer106
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 11

The checks of Lee's equation for generators of node 106.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `36` to `83` of node 106. -/
theorem equations106_from36 :
    (List.range' 36 48).all (equationOK layer106 layer82 layer105 11 112) = true := by
  decide +kernel

/-- Lee's equation at the generators `84` to `121` of node 106. -/
theorem equations106_from84 :
    (List.range' 84 38).all (equationOK layer106 layer82 layer105 11 112) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
