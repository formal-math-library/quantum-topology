/-
Equations of the tree of Piccirillo's knot, part 10.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer106
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 10

The checks of Lee's equation for generators of the nodes
105, 106.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `69` to `90` of node 105. -/
theorem equations105_from69 :
    (List.range' 69 22).all (equationOK layer105 layer89 layer104 10 52) = true := by
  decide +kernel

/-- Lee's equation at the generators `91` to `93` of node 105. -/
theorem equations105_from91 :
    (List.range' 91 3).all (equationOK layer105 layer89 layer104 10 52) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `35` of node 106. -/
theorem equations106_from0 :
    (List.range' 0 36).all (equationOK layer106 layer82 layer105 11 112) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
