/-
The geometric realisation of a finite complex: the notion of the proofs and the official one.
-/
import Canon.Lemmas.SimplicialComplex.OnFinsupp
import Canon.Other.Proofs.Manifold.Triangulation
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# The geometric realisation of a finite complex

The proofs realise a complex on a finite vertex set `V` inside the standard simplex of `V → ℝ`.
The official realisation lies in the finitely supported functions on the vertices.  On a finite set
these are all functions, and the linear isomorphism of the two vector spaces takes the simplex of
every face, and so the whole polyhedron, to its counterpart.

## Main results

* `Published2.Links.SimplicialComplex.image_convexHull_single`: the simplices correspond.
* `Published2.Links.SimplicialComplex.image_realization_space`: the polyhedra correspond.
-/

open Geometry.SimplicialComplex

namespace Published2.Links.SimplicialComplex

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For every set `s` of vertices, the linear isomorphism from the finitely supported functions on
`V` to all functions takes the official simplex with vertex set `s`, the convex hull of the basis
vectors of `s`, onto the closed simplex of the proofs. -/
theorem image_convexHull_single (s : Finset V) :
    Finsupp.linearEquivFunOnFinite ℝ ℝ V ''
        convexHull ℝ ((s.image fun v => Finsupp.single v (1 : ℝ) : Finset (V →₀ ℝ)) :
          Set (V →₀ ℝ)) =
      Canon.closedSimplex s := by
  ext x
  rw [← (Finsupp.linearEquivFunOnFinite ℝ ℝ V).apply_symm_apply x,
    (Finsupp.linearEquivFunOnFinite ℝ ℝ V).injective.mem_set_image, mem_convexHull_image_single]
  refine ⟨fun ⟨h0, h1, h⟩ => ⟨⟨h0, ?_⟩, h⟩, fun ⟨⟨h0, h1⟩, h⟩ => ⟨h0, ?_, h⟩⟩
  · exact (Finset.sum_subset (Finset.subset_univ s) fun v _ => h v).symm.trans h1
  · exact (Finset.sum_subset (Finset.subset_univ s) fun v _ => h v).trans h1

/-- **The geometric realisation.**  For every complex on a finite vertex set, the linear isomorphism
from the finitely supported functions on the vertices to all functions takes the polyhedron of the
official realisation onto the realisation of the proofs. -/
theorem image_realization_space (K : AbstractSimplicialComplex V) :
    Finsupp.linearEquivFunOnFinite ℝ ℝ V '' K.toPreAbstractSimplicialComplex.realization.space =
      Canon.geometricRealization K := by
  have h : K.toPreAbstractSimplicialComplex.realization.space = ⋃ s ∈ K.faces,
      convexHull ℝ ((s.image fun v => Finsupp.single v (1 : ℝ) : Finset (V →₀ ℝ)) :
        Set (V →₀ ℝ)) :=
    Set.biUnion_image
  rw [h, Set.image_iUnion₂]
  exact Set.iUnion₂_congr fun s _ => image_convexHull_single s

end Published2.Links.SimplicialComplex
