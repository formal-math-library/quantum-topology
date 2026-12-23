import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ComplementCertificate
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.Core
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.Drilled
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.Path
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.Table

/-!
# The complement of the knot with four rings

The join of two cycles less the arcs of the grid diagram is the space glued from `43` ideal
tetrahedra.
-/

namespace FurtherProofs.HaydenSundberg.RingDrilling

open Canon Canon.FacetComplex Canon.GluedTetrahedra

/-- **The complement of the link** with these edges in the join is glued from `43` ideal
tetrahedra. -/
theorem nonempty_homeomorph_space {G : GridDiagram 25} (hG : G.joinEdges = gridEdges) :
    Nonempty (↥(realization (2 * (25 + 1)) (joinFacets 25) \
      realization (2 * (25 + 1)) G.joinEdges) ≃ₜ Space idealTable) := by
  obtain ⟨e⟩ := G.nonempty_homeomorph_space_of_drilling (N := 320) (by omega)
    (hG ▸ isPairHomeomorphic_full) canConeOff_link coversFaces_drilledFacets
    isPairHomeomorphic_reduced checkFacets_reduced
  obtain ⟨f⟩ := nonempty_homeomorph_idealTable
  exact ⟨e.trans f⟩

end FurtherProofs.HaydenSundberg.RingDrilling
