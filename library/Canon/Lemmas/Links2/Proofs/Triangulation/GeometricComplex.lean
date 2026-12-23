/-
The complex on the unit vectors of a triangulation: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Topology.SpineModels.Realisation
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Realization
import Canon.Topology.PiecewiseLinear.Triangulated

/-!
# The geometric complex of a triangulation

The proofs realise the simplicial complex of a triangulation on the unit vectors of `Fin n → ℝ`.
The official realisation of an abstract complex lies in the finitely supported functions on its
vertices.  These are all functions, as there are finitely many vertices, and under this
identification of the two vector spaces the two geometric complexes are the same.

## Main results

* `Published2.Links.Triangulation.geometricComplex_eq`: the two notions agree.
-/

open Set Geometry

namespace Published2.Links.Triangulation

variable {M : Type*} [TopologicalSpace M]

/-- **The geometric complex of a triangulation.**  For every triangulation the complex on the unit
vectors that the proofs use is the official realisation of its simplicial complex, carried along the
linear isomorphism that regards a finitely supported function on the vertices as a function. -/
theorem geometricComplex_eq (T : Canon.Triangulation M) :
    T.geometricComplex =
      T.complex.toPreAbstractSimplicialComplex.realization.imageOfInjOn Finsupp.lcoeFun
        (SpineModels.injOn_lcoeFun _) := by
  refine SimplicialComplex.ext (Set.ext fun p => ?_)
  refine Iff.trans ?_ (SpineModels.mem_faces_realise_iff
    (P := T.complex.toPreAbstractSimplicialComplex)).symm
  exact exists_congr fun s => and_congr_right fun _ =>
    Eq.congr_left (Finset.map_eq_image Canon.unitVertex s)

/-- The polyhedra of the two complexes correspond under the identification of the finitely supported
functions on the vertices with all functions. -/
theorem space_geometricComplex_eq (T : Canon.Triangulation M) :
    T.geometricComplex.space =
      (fun x : Fin T.numVertices →₀ ℝ => ⇑x) ''
        T.complex.toPreAbstractSimplicialComplex.realization.space := by
  rw [geometricComplex_eq, SimplicialComplex.space_imageOfInjOn]
  rfl

end Published2.Links.Triangulation
