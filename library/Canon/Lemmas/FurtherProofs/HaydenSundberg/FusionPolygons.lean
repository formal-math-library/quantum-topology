/-
The polygons of a fused knot and the rings about its strands.
-/
import Canon.Lemmas.Knot.PolygonChain.Check
import Canon.Lemmas.FurtherProofs.HaydenSundberg.FlatSite

/-!
# The fused knot and its rings

A knot over a grid of eleven columns and eleven rows is fused, by a band, with an unknot over a grid
of four columns and four rows.  Rows run at height `0`, columns at height `8`, the two columns of
the band at height `5`, and a vertical edge joins them at each corner.  Four flat rings go round
strands of the fused knot.  The first two lie one above the other round the two strands of the
unknot, and the band runs through the lower one.  The third goes round one strand of the knot and
round the band, and the fourth round the band alone.

## Main definitions

* `FurtherProofs.HaydenSundberg.fusedPolygon`: the fused knot.
* `FurtherProofs.HaydenSundberg.cutPolygons`: the two components after the band is cut.
* `FurtherProofs.HaydenSundberg.splitPolygons`: the knot and the unknot, with the two halves of
  the band pulled back.
* `FurtherProofs.HaydenSundberg.ringSite`: the sites of the rings.
-/

noncomputable section

open Knot.PolygonChain
open scoped Manifold

namespace FurtherProofs.HaydenSundberg

/-- The arc that the knot and the fused knot have in common. -/
def knotArc : List Point :=
  [(70, 42, 0), (70, 42, 8), (70, 48, 8), (70, 48, 0), (-38, 48, 0), (-38, 48, 8), (-38, -42, 8),
    (-38, -42, 0), (74, -42, 0), (74, -42, 8), (74, 44, 8), (74, 44, 0), (66, 44, 0), (66, 44, 8),
    (66, 52, 8), (66, 52, 0), (78, 52, 0), (78, 52, 8), (78, 22, 8), (78, 22, 0), (50, 22, 0),
    (50, 22, 8), (50, 50, 8), (50, 50, 0), (72, 50, 0), (72, 50, 8), (72, 40, 8), (72, 40, 0),
    (-40, 40, 0), (-40, 40, 8), (-40, 54, 8), (-40, 54, 0), (68, 54, 0), (68, 54, 8), (68, 46, 8),
    (68, 46, 0), (76, 46, 0), (76, 46, 8), (76, -40, 8), (76, -40, 0)]

/-- The arc that the unknot and the fused knot have in common. -/
def unknotArc : List Point :=
  [(46, 2, 8), (46, 2, 0), (-2, 2, 0), (-2, 2, 8), (-2, -36, 8), (-2, -36, 0), (36, -36, 0),
    (36, -36, 8), (36, -2, 8), (36, -2, 0), (2, -2, 0), (2, -2, 8), (2, -38, 8), (2, -38, 0)]

/-- The edge of the band from the knot to the first long row. -/
def bandStart : List Point :=
  [(-4, -40, 0), (-4, -40, 5), (-4, 18, 5), (-4, 18, 0)]

/-- The edge of the band from the second long row to the knot. -/
def bandEnd : List Point :=
  [(-6, 20, 0), (-6, 20, 5), (-6, 42, 5), (-6, 42, 0)]

/-- The part of the fused knot beyond the long rows of the band. -/
def unknotLoop : List Point :=
  [(46, 18, 0), (46, 18, 8)] ++ unknotArc ++
    [(48, -38, 0), (48, -38, 8), (48, 20, 8), (48, 20, 0)]

/-- The polygon of the fused knot. -/
def fusedPolygon : List Point :=
  knotArc ++ bandStart ++ unknotLoop ++ bandEnd

/-- The polygons of the two components after the band is cut. -/
def cutPolygons : List (List Point) :=
  [knotArc ++ bandStart ++ [(34, 18, 0), (34, 20, 0)] ++ bandEnd,
    unknotLoop ++ [(36, 20, 0), (36, 18, 0)]]

/-- The polygons of the knot and the unknot. -/
def splitPolygons : List (List Point) :=
  [knotArc ++ [(-34, -40, 0), (-34, -40, 5), (-34, 42, 5), (-34, 42, 0)],
    unknotArc ++ [(46, -38, 0), (46, -38, 8)]]

/-- The centres of the rings. -/
def ringCentre : Fin 4 → Point :=
  ![(0, 0, 3), (0, 0, 6), (50, 22, 3), (-5, 19, 1)]

/-- The radii of the rings. -/
def ringRadius : Fin 4 → ℤ :=
  ![32, 32, 12, 4]

/-- The sites of the rings: round cylinders of height one. -/
def ringSite (i : Fin 4) : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) :=
  flatSite ![(ringCentre i).1, (ringCentre i).2.1, (ringCentre i).2.2]
    ![ringRadius i, ringRadius i, 1]

/-- The cylinders of the rings are disjoint. -/
theorem isTwistSites_ringSite : IsTwistSites (𝓡 3) ringSite := by
  refine isTwistSites_flatSite (fun i j => ?_) fun i k hik => ?_
  · fin_cases i <;> fin_cases j <;> norm_num [ringRadius]
  · fin_cases i <;> fin_cases k <;> simp [IsBelow, ringCentre, ringRadius] at hik ⊢ <;> norm_num

end FurtherProofs.HaydenSundberg

end
