import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryAction
import Canon.Lemmas.Links.Hyperbolic.BoundaryMap
import Canon.Lemmas.Links.Proofs.Hyperbolic.SphereAtInfinity

/-!
# The extension of isometries to the sphere at infinity

An isometry of the upper half-space extends to the sphere at infinity `ℝⁿ ∪ {∞}`. The library has
this extension twice, as `Hyperbolic.HalfSpaceModel.boundaryMap` and as
`Published.Hyperbolic.boundaryMap`. The two maps are equal.

## Main results

* `Published.Links.BoundaryMap.boundaryMap`: the two extensions agree.
-/

namespace Published.Links.BoundaryMap

open _root_.Hyperbolic

variable {n : ℕ}

/-- `Hyperbolic.HalfSpaceModel.boundaryMap` is `Published.Hyperbolic.boundaryMap` for every isometry
of the upper half-space: both send a point at infinity to the limit of the isometry there. -/
theorem boundaryMap (g : HalfSpaceModel n ≃ᵢ HalfSpaceModel n) :
    HalfSpaceModel.boundaryMap g = Published.Hyperbolic.boundaryMap g :=
  funext fun p => HalfSpaceModel.boundaryMap_eq g <| by
    simpa only [SphereAtInfinity.boundaryNhds] using Published.Hyperbolic.tendsto_boundaryMap g p

end Published.Links.BoundaryMap
