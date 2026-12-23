import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.SphereLagrangian

/-!
# The sphere as an extended surface, and its tangent vectors

The sphere `S²` is connected and its first real cohomology vanishes, so it is an extended surface
with the zero Lagrangian subspace.  A tangent vector of the sphere at a point `x` is given by its
image in space, which is any vector orthogonal to `x`.

## Main definitions and results

* `CGP.spaceVector x`: the image in space of the tangent vectors of the sphere at `x`, a linear map,
  injective with range the orthogonal complement of `x`.
* `CGP.sphereTangent x w hw`: the tangent vector of the sphere at `x` whose image in space is the
  vector `w`, orthogonal to `x`; `FurtherProofs.DInvariant.CGP.spaceVector_sphereTangent` and
  `FurtherProofs.DInvariant.CGP.spaceVector_injective` characterise it, and
  `FurtherProofs.DInvariant.CGP.sphereTangent_ne_zero` says that it is not zero when `w` is not.
  -/

open scoped Manifold ContDiff

open BordismB FurtherProofs.DInvariant.BordismB

noncomputable section

namespace FurtherProofs.DInvariant.CGP

/-- The sphere `S²` is connected. -/
instance connectedSpace_sphere : ConnectedSpace (ClosedOrientedManifold.sphere 2).carrier :=
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  inferInstanceAs (ConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

end FurtherProofs.DInvariant.CGP
