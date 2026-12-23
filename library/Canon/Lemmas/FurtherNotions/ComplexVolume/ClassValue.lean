/-
The Cheeger–Chern–Simons invariant is the value of a flat connection.
-/
import Canon.Gauge.CheegerChernSimons.Invariant
import Canon.Lemmas.Gauge.CheegerChernSimons.InvariantUnique
import Canon.Lemmas.FurtherNotions.CheegerChernSimons.FundamentalCycle
import Canon.Lemmas.FurtherNotions.CheegerChernSimons.UnipotentTransport
import Canon.Lemmas.FurtherNotions.ComplexVolume.TransportEdges

/-!
# The invariant by flat connections

The value of the Cheeger–Chern–Simons class on the fundamental class of a boundary-unipotent
representation is the integral of a flat connection. So the invariant exists, and it is unique.

## Main results

* `Gauge.isCheegerChernSimonsInvariant_iff`: the invariant by flat connections.
-/

open Matrix
open scoped Manifold ContDiff Real

universe u

namespace Gauge

/-- **The invariant by flat connections:** the invariant of a boundary-unipotent representation is
the Cheeger–Chern–Simons value of a flat connection with this holonomy whose values on the boundary
are strictly upper triangular. -/
theorem isCheegerChernSimonsInvariant_iff {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] {o : Manifold.Orientation (𝓡∂ 3) M} {x₀ : M} {n : ℕ}
    {ρ : FundamentalGroup M x₀ →* SpecialLinearGroup (Fin n) ℂ}
    {v : ℂ ⧸ AddSubgroup.zmultiples (4 * (π : ℂ) ^ 2)} :
    IsCheegerChernSimonsInvariant o ρ v ↔ IsFlatConnectionValue o ρ v := by
  constructor
  · rintro ⟨c, _, hc, ⟨τ, a, z, hN, ha, hz, rfl⟩, rfl⟩
    exact hc.isFlatConnectionValue o ρ hN ha hz
  · intro hv
    have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
    obtain ⟨τ, hN, a, ha⟩ := hv.1.exists_pathTransport
    obtain ⟨z, hz⟩ := Manifold.exists_isFundamentalCycle_halfSpace o
    obtain ⟨c, hc, -⟩ := existsUnique_isCheegerChernSimonsClass n
    exact ⟨c, _, hc, ⟨τ, a, z, hN, ha, hz, rfl⟩,
      (hc.isFlatConnectionValue o ρ hN ha hz).eq_of_compactSpace hv⟩

end Gauge
