/-
Blocks of edges of the state after the third slide, file 3.
-/
import Canon.Lemmas.Knot.CompanionChain.FourthEnds

/-!
# Blocks of edges of the state after the third slide, file 3

## Main results

* `Knot.CompanionChain.fourthStart_block5` and the following: the blocks are apart from all
  edges.
-/

open Knot.PolygonChain

namespace Knot.CompanionChain

/-- A block of edges. -/
theorem fourthStart_block5 : EdgesApartFrom fourthStart (5 * 47) 47 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

/-- A block of edges. -/
theorem fourthStart_block6 : EdgesApartFrom fourthStart (6 * 47) 47 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

end Knot.CompanionChain
