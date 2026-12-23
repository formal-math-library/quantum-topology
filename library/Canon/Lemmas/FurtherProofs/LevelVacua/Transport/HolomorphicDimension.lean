/-
One dimension of the vacua for all pointed curves on a marked surface.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Motions.Holomorphic
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.HolomorphicDimension
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.HolomorphicPolar
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.SegmentDimension

/-!
# The dimension of the vacua

Along the real line of a holomorphic family the expansions of the functions regular off the points
move in analytic families and the fields of motions have analytic series, so the dimension of the
vacua is constant along segments, hence one for all pointed curves on a marked surface.

## Main results

* `LevelVacua.finrank_vacua_eq_of_pointedCurves`: one dimension.
-/

noncomputable section

open BordismB CFT Filter Set Metric Module FarTopology.ConformalBlocks
open scoped Manifold ContDiff Topology

namespace LevelVacua

variable {S : MarkedSurface}

/-- **One dimension of the vacua** for all pointed curves on a marked surface. -/
theorem finrank_vacua_eq_of_pointedCurves (D : LevelData) {m m' : ℕ} (c : PointedCurve S m)
    (c' : PointedCurve S m') (l : S.points → D.Label) :
    finrank ℂ (vacua D c l) = finrank ℂ (vacua D c' l) :=
  finrank_vacua_eq_of_holomorphicFamilies D
    (fun hγ t ht => hγ.exists_analytic_transport t ht) c c' l

end LevelVacua

end
