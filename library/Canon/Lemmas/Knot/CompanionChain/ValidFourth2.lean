/-
Blocks of edges of the state after the third slide, file 2.
-/
import Canon.Lemmas.Knot.CompanionChain.FourthEnds

/-!
# Blocks of edges of the state after the third slide, file 2

## Main results

* `Knot.CompanionChain.fourthStart_block3` and the following: the blocks are apart from all
  edges.
-/

open Knot.PolygonChain

namespace Knot.CompanionChain

/-- A block of edges. -/
theorem fourthStart_block3 : EdgesApartFrom fourthStart (3 * 47) 47 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

/-- A block of edges. -/
theorem fourthStart_block4 : EdgesApartFrom fourthStart (4 * 47) 47 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

end Knot.CompanionChain
