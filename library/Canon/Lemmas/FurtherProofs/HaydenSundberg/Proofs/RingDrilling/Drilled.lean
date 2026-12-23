import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.CoreData
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.RingDrilling.DrilledData

/-!
# Coning off the knot with four rings

The halvings may be coned off, and the facets given for the result have its faces.
-/

namespace FurtherProofs.HaydenSundberg.RingDrilling

open Canon.FacetComplex VolumeConjecture.Expansion

set_option maxRecDepth 100000 in
/-- Coning off is allowed. -/
theorem canConeOff_link :
    canConeOff 320 0 linkMask midpointMask fullFacets fullEdges halvedFacets halvings
      halvingWitness = true :=
  PathKernel.canConeOff_of_check (by decide +kernel)

set_option maxRecDepth 100000 in
/-- These facets have the faces of the coned-off complex. -/
theorem coversFaces_drilledFacets :
    coversFaces (coneFacets 0 linkMask midpointMask halvedFacets) drilledFacets coneInDrilled =
        true ∧
      coversFaces drilledFacets (coneFacets 0 linkMask midpointMask halvedFacets) drilledInCone =
        true :=
  ⟨coversFaces_of_checkFaces (by decide +kernel), coversFaces_of_checkFaces (by decide +kernel)⟩

end FurtherProofs.HaydenSundberg.RingDrilling
