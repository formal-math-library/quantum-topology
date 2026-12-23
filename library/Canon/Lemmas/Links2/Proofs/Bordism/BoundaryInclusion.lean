/-
The inclusion of the two ends into a bordism of the proofs and into an official bordism.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Structure
import Canon.Other.Proofs.Lemmas.TQFT.CornerBordism.InteriorCochain
import Canon.Published2.Bordism.BoundaryInclusion

/-!
# The inclusion of the boundary of a bordism

The inclusion of the incoming and the outgoing manifold into a bordism of the proofs,
`Canon.Bordism.boundaryInclusion`, is the official `Published2.Bordism.boundaryInclusion` of the
corresponding official bordism.

## Main results

* `Published2.Links.Bordism.boundaryInclusion_official`
-/

namespace Published2.Links.Bordism

/-- **The inclusions of the boundary agree.**  A bordism of the proofs and its official bordism have
the same points, by `officialPoint`, and both inclusions take a point of the incoming or of the
outgoing manifold to the same point. -/
theorem boundaryInclusion_official {m : ℕ} {X Y : Canon.ClosedOrientedManifold m}
    (W : Canon.Bordism X Y) (z : X.carrier ⊕ Y.carrier) :
    Published2.Bordism.boundaryInclusion (official W) z =
      officialPoint W (W.boundaryInclusion z) := by
  have h : Manifold.halfLineMk 0 = (0 : EuclideanHalfSpace 1) :=
    Manifold.halfLine_ext (Manifold.halfLineCoord_mk_of_nonneg le_rfl)
  rcases z with z | z
  · exact congrArg (fun t => officialPoint W (W.inCollar (z, t))) h
  · exact congrArg (fun t => officialPoint W (W.outCollar (z, t))) h

end Published2.Links.Bordism
