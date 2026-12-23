import Canon.Lemmas.Hyperbolic.Rigidity.BoundaryFilter
import Canon.Lemmas.Links.Hyperbolic.BoundaryLimit

/-!
# Similarities and the sphere at infinity of the upper half-space

The similarities `(a, r) ↦ (s L a + b, s r)` of the upper half-space model of hyperbolic space, and
the filters of approach to the points of its sphere at infinity, are defined twice in the library.
The definitions agree.

## Main results

* `Published.Links.SphereAtInfinity.similarity`: the similarities are equal.
* `Published.Links.SphereAtInfinity.boundaryNhds`: the filters of approach are equal.
-/

namespace Published.Links.SphereAtInfinity

variable {n : ℕ}

/-- The similarity `Hyperbolic.HalfSpaceModel.similarity` of the upper half-space with factor `s`,
linear part `L` and translation part `b` is `Published.Hyperbolic.similarity`. -/
theorem similarity (s : ℝ) (hs : 0 < s)
    (L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (b : EuclideanSpace ℝ (Fin n)) :
    _root_.Hyperbolic.HalfSpaceModel.similarity s hs L b =
      Published.Hyperbolic.similarity s hs L b :=
  rfl

/-- The filter `Hyperbolic.HalfSpaceModel.boundaryNhds` of the points of the upper half-space that
tend to a point `ξ` of the sphere at infinity is `Published.Hyperbolic.nhdsAtInfinity`. -/
theorem boundaryNhds (ξ : OnePoint (EuclideanSpace ℝ (Fin n))) :
    _root_.Hyperbolic.HalfSpaceModel.boundaryNhds ξ = Published.Hyperbolic.nhdsAtInfinity ξ :=
  (Published.Hyperbolic.nhdsAtInfinity_eq ξ).symm

end Published.Links.SphereAtInfinity
