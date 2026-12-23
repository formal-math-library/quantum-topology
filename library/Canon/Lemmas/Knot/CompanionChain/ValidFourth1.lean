/-
Blocks of edges of the state after the third slide, file 1.
-/
import Canon.Lemmas.Knot.CompanionChain.FourthEnds

/-!
# Blocks of edges of the state after the third slide, file 1

## Main results

* `Knot.CompanionChain.fourthStart_block0` and the following: the blocks are apart from all
  edges.
-/

open Knot.PolygonChain

namespace Knot.CompanionChain

/-- A block of edges. -/
theorem fourthStart_block0 : EdgesApartFrom fourthStart (0 * 47) 47 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

/-- A block of edges. -/
theorem fourthStart_block1 : EdgesApartFrom fourthStart (1 * 47) 47 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

/-- A block of edges. -/
theorem fourthStart_block2 : EdgesApartFrom fourthStart (2 * 47) 47 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

end Knot.CompanionChain
