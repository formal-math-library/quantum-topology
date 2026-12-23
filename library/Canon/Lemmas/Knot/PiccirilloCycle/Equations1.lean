/-
Equations of the tree of Piccirillo's knot, part 1.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 1

The checks of Lee's equation for generators of the nodes
15, 16, 20, 32.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `0` to `22` of node 15. -/
theorem equations15_from0 :
    (List.range' 0 23).all (equationOK layer15 layer7 layer14 7 11) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `33` of node 16. -/
theorem equations16_from0 :
    (List.range' 0 34).all (equationOK layer16 layer0 layer15 6 25) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `29` of node 20. -/
theorem equations20_from0 :
    (List.range' 0 30).all (equationOK layer20 layer16 layer19 8 4) = true := by
  decide +kernel

/-- Lee's equation at the generators `0` to `17` of node 32. -/
theorem equations32_from0 :
    (List.range' 0 18).all (equationOK layer32 layer20 layer31 11 36) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
