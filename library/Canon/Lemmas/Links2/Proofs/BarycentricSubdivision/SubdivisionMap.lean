/-
The linear map of the barycentric subdivision of a finite complex onto the complex.
-/
import Canon.Diagram.MoveBound.Proofs.HalvedComplex.Manifold
import Canon.Published2.BarycentricSubdivision.Realization

/-!
# The map of the subdivision onto the complex

The proof on halved complexes numbers the faces of a finite complex `J`, and writes points of the
polyhedron of its barycentric subdivision as functions of these numbers.  The official points are
functions of the faces themselves.  The two maps onto the polyhedron of `J` are the same.

## Main results

* `Published2.Links.BarycentricSubdivision.subdivisionMap_eq`
-/

open Finset

namespace Published2.Links.BarycentricSubdivision

/-- **The map of the subdivision onto the complex.** For every finite family `J` of finite sets and
all coordinates `y` at their numbers, the map of the proof takes `y` to the value of the official
linear map at the same coordinates, read at the faces. -/
theorem subdivisionMap_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Finset (Finset ι))
    (y : Fin J.card → ℝ) :
    LowDimensionalTopology.subdivisionMap J y = Published2.BarycentricSubdivision.ofSubdivision
      ((Finsupp.equivFunOnFinite.symm y).mapDomain (LowDimensionalTopology.subdivisionFace J)) := by
  funext i
  rw [Published2.BarycentricSubdivision.ofSubdivision, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.finsetSum_apply, LowDimensionalTopology.subdivisionMap, sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ LowDimensionalTopology.subdivisionFace J j <;> simp [hi, div_eq_mul_inv]

end Published2.Links.BarycentricSubdivision
