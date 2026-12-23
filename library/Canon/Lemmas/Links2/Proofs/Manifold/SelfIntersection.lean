/-
The two self-intersection numbers of a surface in an oriented 4-manifold.
-/
import Canon.Manifold.SelfIntersection
import Canon.TopologicalFour.Immersion.SelfIntersection

/-!
# Self-intersection numbers of surfaces

The library has the self-intersection number of a surface in an oriented 4-manifold twice, once for
maps to a manifold with any model and once for maps to a smooth 4-manifold with boundary.  Both
count the double points of the map with their signs, and they agree for every map.

## Main results

* `Published2.Links.SelfIntersection.selfIntersectionNumber_eq`
-/

open scoped Manifold

namespace Published2.Links.SelfIntersection

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {A : Type*} [TopologicalSpace A] [ChartedSpace H A] [IsManifold I 1 A]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M]

/-- **The self-intersection number.**  For every map of an oriented surface to an oriented
4-manifold the two self-intersection numbers are equal. -/
theorem selfIntersectionNumber_eq (oA : Manifold.Orientation I A)
    (oM : Manifold.Orientation (𝓡∂ 4) M) (f : A → M) :
    Manifold.selfIntersectionNumber oA oM f = TopologicalFour.selfIntersectionNumber oA oM f := by
  classical
  have h := finsum_subtype_eq_finsum_cond
    (f := fun p : A × A => Manifold.intersectionSign oA oA oM f f p.1 p.2) fun p => p.1 ≠ p.2
  rw [Manifold.selfIntersectionNumber, TopologicalFour.selfIntersectionNumber, h]
  refine congrArg (· / 2) (finsum_congr fun p => ?_)
  rw [finsum_eq_if, ite_not]

end Published2.Links.SelfIntersection
