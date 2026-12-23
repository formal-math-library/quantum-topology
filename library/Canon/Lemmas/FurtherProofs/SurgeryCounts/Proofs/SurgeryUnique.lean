/-
Two results of surgery on one framed link are diffeomorphic.
-/
import Canon.Lemmas.Kirby.SurgeryOriented
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Manifold.OrientedDiffeomorphic
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Results of surgery are diffeomorphic

Two results of surgery on one framed link of the 3-sphere are related by a homeomorphism that is
smooth and preserves orientation on an open set.  Near a point of it the homeomorphism agrees with
a diffeomorphism, which therefore preserves orientation there, and everywhere because the results
are connected.

## Main results

* `FurtherProofs.SurgeryCounts.diffeomorphic_of_isSurgery`
-/

open scoped Manifold ContDiff
open Set Metric Filter Topology

namespace FurtherProofs.SurgeryCounts

/-- **Uniqueness.**  Two results of surgery on one framed link are diffeomorphic, preserving
orientation. -/
theorem diffeomorphic_of_isSurgery {n : ℕ}
    {L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M}
    {M' : Type} [TopologicalSpace M'] [T2Space M'] [CompactSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M']
    {o' : Manifold.Orientation (𝓡 3) M'}
    (h : Kirby.IsSurgery L M o) (h' : Kirby.IsSurgery L M' o') : o.Diffeomorphic o' := by
  have := h.connectedSpace
  obtain ⟨e, U, hU, ⟨x, hx⟩, hsm, hpr⟩ := h.exists_homeomorph_contMDiffOn_preservesAt h'
  have hreg : ∀ y ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e y := fun y hy => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [hU.mem_nhds hy] with z hz using hsm.contMDiffAt (hU.mem_nhds hz)
    · obtain ⟨D, hD, -⟩ := hpr y hy
      rw [show (mfderiv (𝓡 3) (𝓡 3) e y : _ → _) = D from funext fun v => (hD v).symm]
      exact D.bijective
  obtain ⟨P, hPx, hPc, hPU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx)
  obtain ⟨Φ, hΦ, -⟩ := Manifold3.SmoothUniqueness.exists_diffeomorph_eqOn_homotopic e hPc
    fun y hy => hreg y (hPU hy)
  have hΦx : o.PreservesAt o' Φ x := (hpr x hx).congr_of_eventuallyEq <| by
    filter_upwards [hPx] with y hy using (hΦ hy).symm
  exact ⟨Φ, fun y => hΦx.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
    isPreconnected_univ (fun z _ => Φ.isLocalDiffeomorph z) (mem_univ _) (mem_univ y)⟩

end FurtherProofs.SurgeryCounts
