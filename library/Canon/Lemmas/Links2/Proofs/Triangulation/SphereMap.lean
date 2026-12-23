import Canon.Lemmas.Links2.Triangulation.Surrounds
import Canon.Lemmas.Manifold.SphereTriangulationClass
import Canon.Published2.Triangulation.SphereOfSimplex

/-!
# The triangulation of the sphere as a map

The proofs write the triangulation of the sphere `Sⁿ` by the boundary of the simplex with the
vertices `-(e₀ + ⋯ + eₙ), e₀, …, eₙ` as a map on all tuples of numbers, the radial projection. On
the boundary of the simplex it is the official triangulation of the sphere by this simplex.

## Main results

* `Published2.Links.Triangulation.simplexBasis n`: the simplex, as an affine basis.
* `Published2.Links.Triangulation.sphereTriangulationMap_eq`: the two maps agree on the boundary.
-/

open AbstractSimplicialComplex

namespace Published2.Links.Triangulation

/-- The vertices `-(e₀ + ⋯ + eₙ), e₀, …, eₙ` as an affine basis of `ℝⁿ⁺¹`. -/
noncomputable abbrev simplexBasis (n : ℕ) :
    AffineBasis (Fin (n + 2)) ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
  (Manifold.surrounds_simplexVertex n).affineBasis finrank_euclideanSpace_fin

/-- The origin is an interior point of the simplex. -/
theorem zero_mem_simplexBasis (n : ℕ) : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈
    interior (convexHull ℝ (Set.range (simplexBasis n))) :=
  (Manifold.surrounds_simplexVertex n).zero_mem_interior finrank_euclideanSpace_fin

/-- **The triangulation of the sphere as a map.** On the boundary of the simplex with the vertices
`-(e₀ + ⋯ + eₙ), e₀, …, eₙ`, the map of the proofs is the official triangulation of the sphere `Sⁿ`
by the boundary of this simplex. -/
theorem sphereTriangulationMap_eq {n : ℕ} (y : (simplexBoundaryB n).stdRealization) :
    Manifold.sphereTriangulationMap n y =
      (Published2.Triangulation.sphereOfSimplex (simplexBasis n)
        (zero_mem_simplexBasis n)).toHomeomorph y := by
  refine Subtype.ext ?_
  rw [Manifold.coe_sphereTriangulationMap (Manifold.simplexPoint_ne_zero y.2),
    Manifold.simplexPoint_apply]
  rfl

end Published2.Links.Triangulation
