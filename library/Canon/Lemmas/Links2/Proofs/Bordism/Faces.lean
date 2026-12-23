import Canon.Lemmas.Links2.Proofs.Bordism.BoundaryInclusion
import Canon.Other.Proofs.TQFT.NonSemisimple.DecoratedCobordism

/-!
# The parametrisations of the two ends of a bordism

A bordism of the proofs has a map from the incoming manifold onto its incoming boundary,
`Canon.Bordism.inFace`, and one from the outgoing manifold onto its outgoing boundary,
`Canon.Bordism.outFace`.  They are the two parts of the official inclusion of the boundary,
`Published2.Bordism.boundaryInclusion`.

## Main results

* `Published2.Links.Bordism.boundaryInclusion_official_inl`: the incoming part.
* `Published2.Links.Bordism.boundaryInclusion_official_inr`: the outgoing part.
-/

namespace Published2.Links.Bordism

variable {m : ℕ} {X Y : Canon.ClosedOrientedManifold m} (W : Canon.Bordism X Y)

/-- **The parametrisations of the incoming boundary agree.**  For every bordism `W` of the proofs,
the official inclusion of the boundary is, on the incoming manifold, `Canon.Bordism.inFace`. -/
theorem boundaryInclusion_official_inl (x : X.carrier) :
    Published2.Bordism.boundaryInclusion (official W) (Sum.inl x) = officialPoint W (W.inFace x) :=
  boundaryInclusion_official W (Sum.inl x)

/-- **The parametrisations of the outgoing boundary agree.**  For every bordism `W` of the proofs,
the official inclusion of the boundary is, on the outgoing manifold, `Canon.Bordism.outFace`. -/
theorem boundaryInclusion_official_inr (y : Y.carrier) :
    Published2.Bordism.boundaryInclusion (official W) (Sum.inr y) = officialPoint W (W.outFace y) :=
  boundaryInclusion_official W (Sum.inr y)

end Published2.Links.Bordism
