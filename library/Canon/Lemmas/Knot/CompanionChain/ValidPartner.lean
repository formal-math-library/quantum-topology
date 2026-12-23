/-
The drawing of the mirrored partner is a valid state.
-/
import Canon.Lemmas.Knot.CompanionChain.Basic
import Canon.Lemmas.Knot.PiccirilloPolygon
import Mathlib.Tactic.IntervalCases

/-!
# The drawing of the mirrored partner is valid

## Main results

* `Knot.CompanionChain.isValid_partnerPolygon`: the polygon that draws the mirror of Piccirillo's
  diagram is a valid state, so its runs of checked steps keep it embedded.
-/

open Knot.PolygonChain

namespace Knot.CompanionChain

/-- The state whose polygon draws the mirror of Piccirillo's diagram. -/
abbrev partnerPolygon : List Point := List.ofFn PiccirilloPolygon.mirrorVertex

/-- The first block of edges of the drawing is apart from all edges. -/
theorem partnerPolygon_block0 : EdgesApartFrom [partnerPolygon] (0 * 66) 66 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

/-- The second block of edges of the drawing is apart from all edges. -/
theorem partnerPolygon_block1 : EdgesApartFrom [partnerPolygon] (1 * 66) 66 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

/-- The third block of edges of the drawing is apart from all edges. -/
theorem partnerPolygon_block2 : EdgesApartFrom [partnerPolygon] (2 * 66) 66 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

/-- The fourth block of edges of the drawing is apart from all edges. -/
theorem partnerPolygon_block3 : EdgesApartFrom [partnerPolygon] (3 * 66) 66 :=
  edgesApartFrom_of_blockApartB (by decide +kernel)

/-- **The drawing of the mirrored partner is a valid state.** -/
theorem isValid_partnerPolygon : IsValid [partnerPolygon] :=
  isValid_of_blocks (w := 66) (m := 4) (by decide) (by decide +kernel) fun j hj => by
    interval_cases j
    · exact partnerPolygon_block0
    · exact partnerPolygon_block1
    · exact partnerPolygon_block2
    · exact partnerPolygon_block3

end Knot.CompanionChain
