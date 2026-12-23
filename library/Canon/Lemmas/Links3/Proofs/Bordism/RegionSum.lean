/-
Disjoint unions of the bordisms that realise regions.
-/
import Canon.Lemmas.Bordism.OutgoingRegion.Closed
import Canon.Published3.Bordism.NullBordismSum

/-!
# Disjoint unions of regions

The bordism that realises the union of two disjoint regions of a manifold is the disjoint union of
two compact oriented manifolds with boundary.

## Main results

* `Published3.Links.RegionSum.sumBordism_eq`: the two disjoint unions are equal.
-/

namespace Published3.Links.RegionSum

open BordismB BordismB.ClosedOrientedManifold

/-- The disjoint union of bordisms from the empty manifold used for regions of a manifold is the
disjoint union of compact oriented manifolds with outgoing boundary. -/
theorem sumBordism_eq {m : ℕ} {L L' : ClosedOrientedManifold m} (W : BordismB (empty m) L)
    (W' : BordismB (empty m) L') :
    IsOutgoingRegion.sumBordism W W' = Published3.nullBordismSum W W' :=
  rfl

end Published3.Links.RegionSum
