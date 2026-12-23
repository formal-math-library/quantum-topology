import Canon.Lemmas.Links2.ConnectionForm.Basic
import Canon.Lemmas.Manifold.Pontryagin.ChartForm

/-!
# The connection form of a chart

The proofs on Pontryagin numbers use the connection form of a connection on the tangent bundle of a
four-manifold with boundary in the coordinates of a chart. It is the official connection form in the
trivialization of the tangent bundle that belongs to the chart.

## Main results

* `Published2.Links.Manifold.isConnectionForm_iff_connectionForm`: the official connection forms are
  those with the values of the proofs in the chart.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

namespace Published2.Links.Manifold

open _root_.Manifold

variable {W : Type} [TopologicalSpace W] [ChartedSpace (ModelProd (EuclideanHalfSpace 1)
    (EuclideanSpace ℝ (Fin 3))) W] [IsManifold boundingCorners ∞ W]
  (cov : CovariantDerivative boundingCorners BoundingModel fun x : W =>
    TangentSpace boundingCorners x)

/-- In the trivialization of the chart at `c` the vector field with constant coordinates `v` is
constant. -/
theorem symm_trivializationAt {c p : W} (hp : p ∈ (extChartAt boundingCorners c).source)
    (v : BoundingModel) :
    (trivializationAt BoundingModel (TangentSpace boundingCorners) c).symm p v =
      coordField c v p := by
  rw [extChartAt_source] at hp
  exact (tangentBundleCore boundingCorners W).localTriv_symm_apply (i := achart _ c) hp v

/-- **The connection form of a chart.** A one-form `θ` is officially the connection form of `cov` in
the trivialization of the tangent bundle given by the chart at `c` exactly when, at every point `p`
of the chart, its value on a tangent vector is that of the proofs at the coordinates of `p` and of
the vector. -/
theorem isConnectionForm_iff_connectionForm (c : W)
    (θ : (x : W) → TangentSpace boundingCorners x →L[ℝ] BoundingModel →L[ℝ] BoundingModel) :
    IsConnectionForm cov (trivializationAt BoundingModel (TangentSpace boundingCorners) c) θ ↔
      ∀ p ∈ (extChartAt boundingCorners c).source, ∀ v : TangentSpace boundingCorners p,
        θ p v = connectionForm cov c (extChartAt boundingCorners c p)
          (tangentCoordChange boundingCorners p c p v) := by
  have hbase : (trivializationAt BoundingModel (TangentSpace boundingCorners) c).baseSet =
      (extChartAt boundingCorners c).source := by
    rw [extChartAt_source, TangentBundle.trivializationAt_baseSet]
  rw [isConnectionForm_iff_symm, hbase]
  refine forall₂_congr fun p hp => forall_congr' fun v => ?_
  have hback : ∀ u : TangentSpace boundingCorners p, tangentCoordChange boundingCorners c p p
      (tangentCoordChange boundingCorners p c p u) = u := fun u =>
    (tangentCoordChange_comp ⟨⟨mem_extChartAt_source p, hp⟩, mem_extChartAt_source p⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source p))
  have hforth : ∀ f : BoundingModel, tangentCoordChange boundingCorners p c p
      (tangentCoordChange boundingCorners c p p f) = f := fun f =>
    (tangentCoordChange_comp ⟨⟨hp, mem_extChartAt_source p⟩, hp⟩).trans
      (tangentCoordChange_self hp)
  rw [ContinuousLinearMap.ext_iff]
  refine forall_congr' fun f => ?_
  have hcov : cov (fun q => (trivializationAt BoundingModel (TangentSpace boundingCorners) c).symm
      q f) p = cov (coordField c f) p := by
    have hev : ∀ᶠ q in 𝓝 p, (trivializationAt BoundingModel (TangentSpace boundingCorners) c).symm
        q f = coordField c f q := by
      filter_upwards [extChartAt_source_mem_nhds' hp] with q hq using symm_trivializationAt hq f
    have hd := mdifferentiableAt_coordField hp f
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq (hd.congr_of_eventuallyEq
      (hev.mono fun q hq => congrArg (TotalSpace.mk' BoundingModel q) hq)) hd Filter.univ_mem hev
  rw [hcov, symm_trivializationAt hp, connectionForm_eq cov hp, hback]
  exact ⟨fun h => (hforth _).symm.trans (congrArg _ h.symm), fun h => (hback _).symm.trans
    (congrArg _ h.symm)⟩

end Published2.Links.Manifold
