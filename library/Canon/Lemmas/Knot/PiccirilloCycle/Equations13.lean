/-
Equations of the tree of Piccirillo's knot, part 13.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer106
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 13

The checks of Lee's equation for generators of node 106.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `175` to `192` of node 106. -/
theorem equations106_from175 :
    (List.range' 175 18).all (equationOK layer106 layer82 layer105 11 112) = true := by
  decide +kernel

/-- Lee's equation at the generators `193` to `207` of node 106. -/
theorem equations106_from193 :
    (List.range' 193 15).all (equationOK layer106 layer82 layer105 11 112) = true := by
  decide +kernel

/-- Lee's equation at the generators `208` to `211` of node 106. -/
theorem equations106_from208 :
    (List.range' 208 4).all (equationOK layer106 layer82 layer105 11 112) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
