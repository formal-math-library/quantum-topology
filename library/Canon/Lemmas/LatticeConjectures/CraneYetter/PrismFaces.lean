/-
The faces of the tetrahedra and four-simplices of the prism.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismSimplices
import Canon.Lemmas.LatticeConjectures.CraneYetter.PrismTriangles

/-!
# The faces of the simplices of the prism

The four-simplex over a tetrahedron at its vertex `v` has two faces that are its copies in the
sections at `v` and at `v + 1`; the other three stand over the faces of the tetrahedron at `v`.
The tetrahedron over a triangle at its vertex `v` has two faces that are its copies in these
sections; the other two stand over the edges of the triangle at `v`. So every new simplex of one
stage is determined by a simplex of the triangulation at that vertex.

## Main results

* `LatticeConjectures.faces_uprightTetrahedron`: the faces of the tetrahedra over triangles.
* `LatticeConjectures.faces_prismFourSimplex`: the faces of the four-simplices.
-/

open PreAbstractSimplicialComplex TriangulationB CraneYetter

namespace LatticeConjectures

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The copy of a triangle of `T` in the section at `k`. -/
noncomputable abbrev sectionTriangle (k : ℕ)
    (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    T.prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTriangle :=
  mapTriangle (sectionEmb T k) (fun _ hs => map_sectionEmb_mem T k hs) t

/-- The copy of a tetrahedron of `T` in the section at `k`. -/
noncomputable abbrev sectionTetrahedron (k : ℕ)
    (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    T.prism.toTriangulationB.complex.toPreAbstractSimplicialComplex.OrdTetrahedron :=
  mapTetrahedron (sectionEmb T k) (fun _ hs => map_sectionEmb_mem T k hs) τ

/-- The faces of the tetrahedra over a triangle: at each of its vertices the copies of the
triangle in the sections before and after the vertex, and two triangles over the edges there. -/
theorem faces_uprightTetrahedron (t : T.complex.toPreAbstractSimplicialComplex.OrdTriangle) :
    ((uprightTetrahedron T t 0).face0 = sectionTriangle T t.1.1 t ∧
      (uprightTetrahedron T t 0).face1 = sectionTriangle T ((t.1.1 : ℕ) + 1) t ∧
      (uprightTetrahedron T t 0).face2 = prismTriangle T (.inr (t.edge1, false)) ∧
      (uprightTetrahedron T t 0).face3 = prismTriangle T (.inr (t.edge2, false))) ∧
    ((uprightTetrahedron T t 1).face0 = prismTriangle T (.inr (t.edge0, false)) ∧
      (uprightTetrahedron T t 1).face1 = sectionTriangle T t.1.2.1 t ∧
      (uprightTetrahedron T t 1).face2 = sectionTriangle T ((t.1.2.1 : ℕ) + 1) t ∧
      (uprightTetrahedron T t 1).face3 = prismTriangle T (.inr (t.edge2, true))) ∧
    ((uprightTetrahedron T t 2).face0 = prismTriangle T (.inr (t.edge0, true)) ∧
      (uprightTetrahedron T t 2).face1 = prismTriangle T (.inr (t.edge1, true)) ∧
      (uprightTetrahedron T t 2).face2 = sectionTriangle T t.1.2.2 t ∧
      (uprightTetrahedron T t 2).face3 = sectionTriangle T ((t.1.2.2 : ℕ) + 1) t) := by
  have hab : (t.1.1 : ℕ) < t.1.2.1 := t.2.1
  have hbc : (t.1.2.1 : ℕ) < t.1.2.2 := t.2.2.1
  refine ⟨⟨?_, ?_, rfl, rfl⟩, ⟨rfl, ?_, ?_, rfl⟩, ⟨rfl, rfl, ?_, ?_⟩⟩ <;>
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    first
    | exact (sectionEmb_of_lt T (by omega)).symm
    | exact (sectionEmb_of_le T (by omega)).symm

/-- The faces of the four-simplices over a tetrahedron: at each of its vertices the copies of the
tetrahedron in the sections before and after the vertex, and the tetrahedra over its faces
there. -/
theorem faces_prismFourSimplex (τ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron) :
    ((prismFourSimplex T τ 0).face0 = sectionTetrahedron T τ.1.1 τ ∧
      (prismFourSimplex T τ 0).face1 = sectionTetrahedron T ((τ.1.1 : ℕ) + 1) τ ∧
      (prismFourSimplex T τ 0).face2 = uprightTetrahedron T τ.face1 0 ∧
      (prismFourSimplex T τ 0).face3 = uprightTetrahedron T τ.face2 0 ∧
      (prismFourSimplex T τ 0).face4 = uprightTetrahedron T τ.face3 0) ∧
    ((prismFourSimplex T τ 1).face0 = uprightTetrahedron T τ.face0 0 ∧
      (prismFourSimplex T τ 1).face1 = sectionTetrahedron T τ.1.2.1 τ ∧
      (prismFourSimplex T τ 1).face2 = sectionTetrahedron T ((τ.1.2.1 : ℕ) + 1) τ ∧
      (prismFourSimplex T τ 1).face3 = uprightTetrahedron T τ.face2 1 ∧
      (prismFourSimplex T τ 1).face4 = uprightTetrahedron T τ.face3 1) ∧
    ((prismFourSimplex T τ 2).face0 = uprightTetrahedron T τ.face0 1 ∧
      (prismFourSimplex T τ 2).face1 = uprightTetrahedron T τ.face1 1 ∧
      (prismFourSimplex T τ 2).face2 = sectionTetrahedron T τ.1.2.2.1 τ ∧
      (prismFourSimplex T τ 2).face3 = sectionTetrahedron T ((τ.1.2.2.1 : ℕ) + 1) τ ∧
      (prismFourSimplex T τ 2).face4 = uprightTetrahedron T τ.face3 2) ∧
    ((prismFourSimplex T τ 3).face0 = uprightTetrahedron T τ.face0 2 ∧
      (prismFourSimplex T τ 3).face1 = uprightTetrahedron T τ.face1 2 ∧
      (prismFourSimplex T τ 3).face2 = uprightTetrahedron T τ.face2 2 ∧
      (prismFourSimplex T τ 3).face3 = sectionTetrahedron T τ.1.2.2.2 τ ∧
      (prismFourSimplex T τ 3).face4 = sectionTetrahedron T ((τ.1.2.2.2 : ℕ) + 1) τ) := by
  have hab : (τ.1.1 : ℕ) < τ.1.2.1 := τ.2.1
  have hbc : (τ.1.2.1 : ℕ) < τ.1.2.2.1 := τ.2.2.1
  have hcd : (τ.1.2.2.1 : ℕ) < τ.1.2.2.2 := τ.2.2.2.1
  refine ⟨⟨?_, ?_, rfl, rfl, rfl⟩, ⟨rfl, ?_, ?_, rfl, rfl⟩, ⟨rfl, rfl, ?_, ?_, rfl⟩,
    ⟨rfl, rfl, rfl, ?_, ?_⟩⟩ <;>
    refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))) <;>
    first
    | exact (sectionEmb_of_lt T (by omega)).symm
    | exact (sectionEmb_of_le T (by omega)).symm

end LatticeConjectures
