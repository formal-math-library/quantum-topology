/-
Equations of the tree of Piccirillo's knot, part 9.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Equations of the tree of Piccirillo's knot, part 9

The checks of Lee's equation for generators of node 105.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- Lee's equation at the generators `32` to `51` of node 105. -/
theorem equations105_from32 :
    (List.range' 32 20).all (equationOK layer105 layer89 layer104 10 52) = true := by
  decide +kernel

/-- Lee's equation at the generators `52` to `68` of node 105. -/
theorem equations105_from52 :
    (List.range' 52 17).all (equationOK layer105 layer89 layer104 10 52) = true := by
  decide +kernel

end PiccirilloCycle

end Knot
