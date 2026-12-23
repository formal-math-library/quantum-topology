import Canon.Lemmas.LatticeDynamics.CommutingNet
import Canon.Published.QuantumLattice.LocalNet

/-!
# Commuting nets and local nets

The nets of subalgebras `LatticeDynamics.IsCommutingNet`, for which the evolutions of lattice
systems are localised, are the local nets `Published.QuantumLattice.IsLocalNet`.
-/

namespace Published.Links.CommutingNet

/-- **Commuting nets are local nets.** A family of star subalgebras, one for each finite set of
sites, is a commuting net `LatticeDynamics.IsCommutingNet` exactly if it is a local net
`Published.QuantumLattice.IsLocalNet`. -/
theorem isCommutingNet_iff {V A : Type*} [CStarAlgebra A] {P : Finset V → StarSubalgebra ℂ A} :
    LatticeDynamics.IsCommutingNet P ↔ QuantumLattice.IsLocalNet P :=
  ⟨fun h => ⟨h.isClosed, h.mono, fun hXY _ _ ha hb => h.commute hXY _ ha _ hb⟩,
    fun h => ⟨h.monotone, fun _ _ hXY _ ha _ hb => h.commute hXY ha hb, h.isClosed⟩⟩

end Published.Links.CommutingNet
