/-
Equations of the tree of Piccirillo's knot, part 2.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 2

The checks of Lee's equation for generators of the nodes
32, 53.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `18` to `33` of node 32. -/
theorem equations32_from18 :
    (List.range' 18 16).all (equationOK layer32 layer20 layer31 11 36) = true := by
  decide +kernel

/-- Lee's equation at the generators `34` to `48` of node 32. -/
theorem equations32_from34 :
    (List.range' 34 15).all (equationOK layer32 layer20 layer31 11 36) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `23` of node 53. -/
theorem equations53_from0 :
    (List.range' 0 24).all (equationOK layer53 layer39 layer52 7 18) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
