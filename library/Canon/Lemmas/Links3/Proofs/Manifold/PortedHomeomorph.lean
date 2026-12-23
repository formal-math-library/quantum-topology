import Canon.Lemmas.Links3.Proofs.Manifold.PortedOrientation
import Canon.Lemmas.Manifold.Orientation.HomeomorphChart
import Canon.Lemmas.Port.Compare.LocalDegree
import Canon.Lemmas.Port.Notions.Manifold.OrientedHomeomorph
import Canon.Lemmas.Topology.LocalDegreeBall

/-!
# Orientation-preserving homeomorphisms of the ported lemmas

The ported lemmas read the effect of a continuous map on orientations from its local degree on small
spheres in charts. For homeomorphisms this is the official notion, which asks for a deformation to
an affine isomorphism on a whole neighbourhood.

## Main results

* `Published3.Links.PortedHomeomorph.isTopologicallyOrientationPreserving_iff`
-/

open Metric Filter Set Module
open scoped Manifold Topology

namespace Published3.Links.PortedHomeomorph

variable {n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- **Homeomorphisms.** A homeomorphism of oriented manifolds, with boundary or without, preserves
orientation in the sense of the ported lemmas exactly when it does so officially. Every orientation
of the ported lemmas is `o.toPort` for one official orientation `o`, by
`Published3.Links.PortedOrientation.bijective_toPort`. -/
theorem isTopologicallyOrientationPreserving_iff (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation J N) (h : M ≃ₜ N) :
    Port.IsTopologicallyOrientationPreserving o.toPort o'.toPort h ↔
      o.HomeomorphPreserves o' h := by
  rw [Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart]
  constructor
  · rintro ⟨-, hh⟩ x hx
    obtain ⟨L, hL, hdeg⟩ := hh x hx
    obtain ⟨A, hA, hA'⟩ := (Port.preservesOrientation_iff_exists_linearEquiv _ _ _).1 hL
    set φ := extChartAt I x with hφ
    set ψ := extChartAt J (h x) with hψ
    have hx0 : φ.symm (φ x) = x := φ.left_inv (mem_extChartAt_source x)
    have htarget : φ.target ∈ 𝓝 (φ x) :=
      mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)
    -- the map in charts is continuous near the point
    have hc : ∀ᶠ v in 𝓝 (φ x), ContinuousAt (fun v => L.symm (ψ (h (φ.symm v)))) v := by
      have hsource : ∀ᶠ v in 𝓝 (φ x), h (φ.symm v) ∈ ψ.source :=
        (h.continuous.continuousAt.comp (continuousAt_extChartAt_symm x)).preimage_mem_nhds
          (by rw [Function.comp_apply, hx0]; exact extChartAt_source_mem_nhds (h x))
      filter_upwards [htarget, hsource] with v hv hv'
      exact L.symm.continuous.continuousAt.comp (ContinuousAt.comp (g := ψ)
        (continuousAt_extChartAt' hv')
        (h.continuous.continuousAt.comp (continuousAt_extChartAt_symm'' hv)))
    obtain ⟨ε, hε, K, hK, hK01, hK0⟩ :=
      (Port.Compare.preservingAt_of_portPreservingAt hc hdeg).exists_ball_homotopy
    refine ⟨A, ball (φ x) ε, fun z => ψ (h x) + L (K (z.2, z.1)), hA', ball_mem_nhds _ hε, ?_,
      fun v hv => ⟨?_, ?_, fun t ht => ?_⟩⟩
    · exact continuousOn_const.add (L.continuous.comp_continuousOn
        (hK.comp (continuous_snd.prodMk continuous_fst).continuousOn fun z hz => ⟨hz.2, hz.1⟩))
    · show ψ (h x) + L (K (0, v)) = _
      rw [(hK01 v hv).1, map_sub, L.apply_symm_apply, L.apply_symm_apply, hx0]
      exact add_sub_cancel _ _
    · show ψ (h x) + L (K (1, v)) - ψ (h x) = _
      rw [(hK01 v hv).2, add_sub_cancel_left]
      exact (hA _).symm
    · show ψ (h x) + L (K (t, v)) = _ ↔ _
      rw [add_eq_left, L.map_eq_zero_iff]
      exact hK0 t ht v hv
  · intro hh
    refine ⟨h.continuous, fun x hx => ?_⟩
    obtain ⟨A, U, G, hA, hU, hG, hGv⟩ := hh x hx
    let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (show EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) from
        A).toContinuousLinearEquiv
    refine ⟨L, (Port.preservesOrientation_iff_exists_linearEquiv _ _ _).2 ⟨A, fun v => rfl, hA⟩,
      Port.Compare.portPreservingAt_of_preservingAt ?_⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hx0 : (extChartAt I x).symm (extChartAt I x x) = x :=
      (extChartAt I x).left_inv (mem_extChartAt_source x)
    refine isOrientationPreservingAt_of_homotopy ?_ hε
      (fun t v => L.symm (G (v, t) - extChartAt J (h x) (h x))) ?_ (fun v hv => ?_)
      (fun v hv => ?_) fun t ht v hv => ?_
    · refine L.symm.continuous.continuousAt.comp (ContinuousAt.comp (g := extChartAt J (h x)) ?_
        (h.continuous.continuousAt.comp (continuousAt_extChartAt_symm x)))
      rw [hx0]
      exact continuousAt_extChartAt (h x)
    · exact L.symm.continuous.comp_continuousOn (ContinuousOn.sub (hG.comp
        (continuous_snd.prodMk continuous_fst).continuousOn
          fun z hz => ⟨hball hz.2.1, hz.1⟩) continuousOn_const)
    · rw [(hGv v (hball hv.1)).1, map_sub, hx0]
    · rw [(hGv v (hball hv.1)).2.1]
      exact L.symm_apply_apply _
    · rw [Ne, L.symm.map_eq_zero_iff, sub_eq_zero, (hGv v (hball hv.1)).2.2 t ht]
      exact hv.2

end Published3.Links.PortedHomeomorph
