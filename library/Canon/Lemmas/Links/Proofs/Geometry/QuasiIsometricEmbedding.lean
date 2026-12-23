import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryMap
import Canon.Published.Geometry.QuasiIsometricEmbedding

/-!
# Quasi-isometric embeddings of the upper half-space

`Hyperbolic.HalfSpaceModel.IsCoarseBilipschitz` is a condition on self-maps of the upper half-space
with its hyperbolic metric. `Published.Geometry.IsQuasiIsometricEmbeddingWith` is a condition on
maps between any two metric spaces. The first is the second for the upper half-space, with the same
two constants.

## Main result

* `Published.Links.QuasiIsometricEmbedding.isCoarseBilipschitz_iff`: the two conditions agree.
-/

namespace Published.Links.QuasiIsometricEmbedding

open Hyperbolic Published.Geometry

/-- **Quasi-isometric embeddings.** A self-map `F` of the upper half-space satisfies
`Hyperbolic.HalfSpaceModel.IsCoarseBilipschitz` exactly when it is a quasi-isometric embedding
`Published.Geometry.IsQuasiIsometricEmbeddingWith`, with the same multiplicative constant `L` and
the same additive constant `C`. -/
theorem isCoarseBilipschitz_iff {n : ℕ} (L C : ℝ) (F : HalfSpaceModel n → HalfSpaceModel n) :
    HalfSpaceModel.IsCoarseBilipschitz L C F ↔ IsQuasiIsometricEmbeddingWith L C F :=
  ⟨fun h => ⟨h.one_le, h.nonneg, fun p q => inv_mul_eq_div L (dist p q) ▸ h.lower p q, h.upper⟩,
    fun h => ⟨h.one_le, h.nonneg, h.dist_le, fun p q =>
      inv_mul_eq_div L (dist p q) ▸ h.le_dist p q⟩⟩

end Published.Links.QuasiIsometricEmbedding
