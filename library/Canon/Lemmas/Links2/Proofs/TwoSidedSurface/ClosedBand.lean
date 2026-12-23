import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.DiscBand
import Canon.Lemmas.Links2.Proofs.ThreeManifold.TwoSidedCut
import Canon.Published2.TwoSidedSurface.ClosedNeighbourhood

/-!
# The closed band of a collared surface

The proofs cut a 3-manifold along the closed band of a compact surface with a collar on both sides.
It is the official closed product neighbourhood of the surface.

## Main results

* `Published2.Links.TwoSidedSurface.closedBand_eq`
-/

namespace Published2.Links.TwoSidedSurface

/-- **The closed band** of a collared compact surface is the closed product neighbourhood given by
its bicollar. -/
theorem closedBand_eq {M : Type} [TopologicalSpace M] (C : Canon.TwoSidedCut M) :
    LowDimensionalTopology.Tower.closedBand C =
      Published2.TwoSidedSurface.closedNeighbourhood (ThreeManifold.twoSidedCutEquiv M C).2 :=
  rfl

end Published2.Links.TwoSidedSurface
