/-
Structure of node 106 of the tree of Piccirillo's knot.
-/
import Canon.Lemmas.Knot.PiccirilloCycle.Layer106
import Canon.Lemmas.Knot.PiccirilloCycle.Layers

/-!
# Structure of node 106 of the tree of Piccirillo's knot

A node passes the check of tables, heights and degrees.
-/

namespace Knot

namespace PiccirilloCycle

open KhovanovB ColourCycle

/-- The tables, heights and degrees of node 106. -/
theorem structure106 :
    structureOK 110 layer106 layer82 layer105
      [4, 2, 48, 47, 3, 13]
      [46, 14, 45, 15, 28, 25, 54, 0, 16, 44, 26, 27] = true := by
  decide +kernel

end PiccirilloCycle

end Knot
