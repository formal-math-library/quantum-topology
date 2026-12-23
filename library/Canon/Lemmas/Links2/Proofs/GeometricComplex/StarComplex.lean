/-
The closed star of a vertex as a complex, in the proofs and officially.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.StarComplex
import Canon.SimplicialComplex.StarLink
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# The star complex of a vertex: the two definitions agree

The proofs take the closed star of a point `v` of a geometric complex as the complex of the faces
that span a face with `v`.  For a vertex `v` its simplices are those of the official star, which is
a complex without geometry; for any other point there are none.

## Main results

* `Published2.Links.GeometricComplex.starComplex_eq_simplexStar`: the official star of the vertex in
  the underlying abstract complex.
* `Published2.Links.GeometricComplex.starComplex_eq_star`: the star as a geometric complex.
-/

open Geometry

namespace Published2.Links.GeometricComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  (K : SimplicialComplex ℝ E) {v : E}

/-- **Star complexes.**  The simplices of the star complex of a vertex in the proofs are those of
the official star of the vertex. -/
theorem starComplex_eq_simplexStar (hv : {v} ∈ K.faces) :
    (Canon.Ends.starComplex K v).toPreAbstractSimplicialComplex =
      K.toPreAbstractSimplicialComplex.simplexStar ⟨{v}, hv⟩ := by
  ext s
  constructor
  · exact fun hs => ⟨K.nonempty_of_mem_faces hs.1, _, hs.2,
      Finset.singleton_subset_iff.2 (Finset.mem_insert_self v s), Finset.subset_insert v s⟩
  · rintro ⟨hs, u, hu, hvu, hsu⟩
    exact ⟨K.down_closed hu hsu hs, K.down_closed hu (Finset.insert_subset
      (Finset.singleton_subset_iff.1 hvu) hsu) (Finset.insert_nonempty v s)⟩

/-- The star complex of a point that is not a vertex has no simplices. -/
theorem faces_starComplex_eq_empty (hv : {v} ∉ K.faces) : (Canon.Ends.starComplex K v).faces = ∅ :=
  Set.eq_empty_of_forall_notMem fun s hs => hv (K.down_closed hs.2
    (Finset.singleton_subset_iff.2 (Finset.mem_insert_self v s)) (Finset.singleton_nonempty v))

variable (v) in
/-- The star complex of a point in the proofs is the star of the point as a geometric complex. -/
theorem starComplex_eq_star : Canon.Ends.starComplex K v = K.star {v} := by
  ext s
  exact Iff.rfl

end Published2.Links.GeometricComplex
