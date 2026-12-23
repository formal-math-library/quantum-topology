/-
Parallel transport of vacua.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.Charts
import Canon.Lemmas.FurtherProofs.LevelVacua.Connection.Flat
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.FlatFamily
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.HolomorphicDimension
import Canon.Lemmas.FurtherProofs.LevelVacua.Transport.Horizontal

/-!
# Parallel transport

The smooth families of pointed curves have transport charts, the connection is flat on the vacua
of those over the plane, and all pointed curves on a marked surface have vacua of one dimension.
So the vacua have parallel transport.

## Main results

* `LevelVacua.hasParallelTransport`.
-/

noncomputable section

open BordismB FarTopology.ConformalBlocks

namespace LevelVacua

/-- **The vacua have parallel transport** on every labelled marked surface. -/
theorem hasParallelTransport (D : LevelData) {S : MarkedSurface} (l : S.points → D.Label) :
    HasParallelTransport D l where
  exists_horizontal {m} {c} hc t₀ v hv := by
    classical
    exact exists_isHorizontal_vacua (c := c)
      (PointedCurve.isSmoothFamily_iff_isSmoothPath.2 hc).hasTransportCharts
      (fun s t => finrank_vacua_eq_of_pointedCurves D (c s) (c t) l) t₀ hv
  eq_of_horizontal {m} {c} hc {Φ Ψ} hΦv hΦ hΨv hΨ {t₀} h₀ t := by
    classical
    exact congrFun (isHorizontal_vacua_unique (c := c)
      (PointedCurve.isSmoothFamily_iff_isSmoothPath.2 hc).hasTransportCharts hΦv hΦ hΨv hΨ h₀) t
  horizontal_square {m} {H} hH {Φ} hv ht {t₀} h₀ t := by
    classical
    exact isHorizontal_fst_of_square hH.hasTransportCharts (isFlatOnVacua D l hH) hv ht h₀ t

end LevelVacua

end
