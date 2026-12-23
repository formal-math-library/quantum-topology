import Canon.Other.Proofs.Lemmas.Manifold.PL.Polygon
import Canon.Published2.Polytope.Cyclic
import Mathlib.Analysis.Convex.Combination

/-!
# Polygons on the standard parabola

The proofs draw convex polygons with vertices `Canon.parabolaVertex a = (a, a²)`. The standard
parabola is the official moment curve of the plane, and the polygons are the official cyclic
polytopes of dimension two, the coordinate space `Fin 2 → ℝ` being the Euclidean plane without its
norm.

## Main results

* `Published2.Links.Polytope.ofLp_momentCurve_two`: the points of the curve agree.
* `Published2.Links.Polytope.image_cyclicPolytope_two`: the polygons with finitely many vertices
  agree.
* `Published2.Links.Polytope.modelPolygon_eq_iUnion`: a polygon with any set of vertices is the
  union of the cyclic polytopes on finitely many of them.
-/

open Set

namespace Published2.Links.Polytope

open Published2.Polytope

/-- For every real number `a` the point of the moment curve of the plane with parameter `a` has the
coordinates of `Canon.parabolaVertex a`. -/
theorem ofLp_momentCurve_two (a : ℝ) : (momentCurve 2 a).ofLp = Canon.parabolaVertex a := by
  funext i
  fin_cases i <;> simp [momentCurve, Canon.parabolaVertex]

/-- For every finite set `T` of real numbers the polygon `Canon.modelPolygon T` is the cyclic
polytope in the plane with the parameters `T`. -/
theorem image_cyclicPolytope_two (T : Finset ℝ) :
    WithLp.ofLp '' cyclicPolytope 2 T = Canon.modelPolygon T := by
  have h := (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toLinearMap.image_convexHull (momentCurve 2 '' T)
  refine h.trans ?_
  rw [Canon.modelPolygon, image_image]
  exact congrArg _ (image_congr fun a _ => ofLp_momentCurve_two a)

/-- For every set `S` of real numbers, also an infinite one, the polygon `Canon.modelPolygon S` is
the union of the cyclic polytopes whose parameters are finitely many elements of `S`. -/
theorem modelPolygon_eq_iUnion (S : Set ℝ) :
    Canon.modelPolygon S =
      ⋃ (T : Finset ℝ) (_ : (T : Set ℝ) ⊆ S), WithLp.ofLp '' cyclicPolytope 2 T := by
  simp only [image_cyclicPolytope_two]
  refine Subset.antisymm ?_ (iUnion₂_subset fun T hT => Canon.modelPolygon_mono hT)
  rw [Canon.modelPolygon, convexHull_eq_union_convexHull_finite_subsets]
  refine iUnion₂_subset fun t ht => ?_
  obtain ⟨T, hT, rfl⟩ := Finset.subset_set_image_iff.1 ht
  refine subset_iUnion₂_of_subset T hT ?_
  rw [Finset.coe_image]
  rfl

end Published2.Links.Polytope
