/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicTopology.HQFT.Basic
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.HQFT.StateSum.Marks
import Canon.Lemmas.Topology.SumPartsHomeomorph
import Canon.Lemmas.Triangulation.ClassMap
import Canon.Lemmas.Triangulation.SumPoints

/-!
# The mark of a disjoint union

Two marks of the pieces give a mark of a disjoint union of X-surfaces, whose vertices are those
of the first followed by those of the second.  Its colourings are the pairs of colourings.

## Main definitions

* `HQFT.StateSum.Mark.union`: the mark of a disjoint union.
* `HQFT.StateSum.Mark.unionColEquiv`: its colourings are the pairs of colourings.
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold ContDiff

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {X : Type v'} [TopologicalSpace X] {x : X} {M N L : XManifold.{u} X x 2}

/-- The disjoint union of the pieces is homeomorphic to their union. -/
def unionHomeomorph (D : M.DisjointUnion N L) : M.M ⊕ N.M ≃ₜ L.M :=
  Homeomorph.ofIsComplRange D.isLocalDiffeomorph_i.isLocalHomeomorph.continuous
    D.isLocalDiffeomorph_j.isLocalHomeomorph.continuous D.injective_i D.injective_j
    D.isCompl_range

variable (D : M.DisjointUnion N L) (m : Mark x M) (m' : Mark x N)

/-- The triangulation of a disjoint union given by triangulations of the pieces. -/
def unionTriangulation : TriangulationB L.M :=
  (m.T.sum m'.T).mapHomeomorph (unionHomeomorph D)

/-- A point with the coordinates of a point of the first piece is its image. -/
theorem unionTriangulation_apply_inl (y : m.T.complex.stdRealization)
    (y' : (unionTriangulation D m m').complex.stdRealization)
    (h : ∀ v, y'.1 (Fin.castAdd m'.T.numVertices v) = y.1 v) :
    (unionTriangulation D m m').toHomeomorph y' = D.i (m.T.toHomeomorph y) :=
  congrArg (unionHomeomorph D) (m.T.sum_toHomeomorph_of_castAdd m'.T y y' h)

/-- A point with the coordinates of a point of the second piece is its image. -/
theorem unionTriangulation_apply_inr (y : m'.T.complex.stdRealization)
    (y' : (unionTriangulation D m m').complex.stdRealization)
    (h : ∀ v, y'.1 (Fin.natAdd m.T.numVertices v) = y.1 v) :
    (unionTriangulation D m m').toHomeomorph y' = D.j (m'.T.toHomeomorph y) :=
  congrArg (unionHomeomorph D) (m.T.sum_toHomeomorph_of_natAdd m'.T y y' h)

/-- The vertices of the first piece in the disjoint union. -/
theorem unionTriangulation_vertex_castAdd (v : Fin m.T.numVertices) :
    (unionTriangulation D m m').vertex (Fin.castAdd m'.T.numVertices v) = D.i (m.T.vertex v) :=
  unionTriangulation_apply_inl D m m' _ _ fun w =>
    ((unionTriangulation D m m').complex.vertex_apply _ _).trans
      ((if_congr (Fin.castAdd_injective _ _).eq_iff rfl rfl).trans
        (m.T.complex.vertex_apply v w).symm)

/-- The vertices of the second piece in the disjoint union. -/
theorem unionTriangulation_vertex_natAdd (v : Fin m'.T.numVertices) :
    (unionTriangulation D m m').vertex (Fin.natAdd m.T.numVertices v) = D.j (m'.T.vertex v) :=
  unionTriangulation_apply_inr D m m' _ _ fun w =>
    ((unionTriangulation D m m').complex.vertex_apply _ _).trans
      ((if_congr (Fin.natAdd_injective _ _).eq_iff rfl rfl).trans
        (m'.T.complex.vertex_apply v w).symm)

/-- The faces of the disjoint union are those of the pieces. -/
theorem mem_unionTriangulation_faces {s : Finset (Fin (m.T.numVertices + m'.T.numVertices))} :
    s ∈ (unionTriangulation D m m').faces ↔
      (∃ t ∈ m.T.faces, t.image (Fin.castAdd m'.T.numVertices) = s) ∨
        ∃ t ∈ m'.T.faces, t.image (Fin.natAdd m.T.numVertices) = s :=
  m.T.mem_sum_faces m'.T

/-- The mark of a disjoint union: the disjoint union of the triangulations, with the paths of the
marks of the pieces. -/
def Mark.union : Mark x L where
  T := unionTriangulation D m m'
  isOfClass := by
    refine ⟨le_rfl, fun s hs => ?_⟩
    rcases (mem_unionTriangulation_faces D m m').1 hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact m.isOfClass.exists_extension_image D.isLocalDiffeomorph_i (by simp)
        (Fin.castAdd_injective _ _) (unionTriangulation_apply_inl D m m') ht
    · exact m'.isOfClass.exists_extension_image D.isLocalDiffeomorph_j (by simp)
        (Fin.natAdd_injective _ _) (unionTriangulation_apply_inr D m m') ht
  path v :=
    Fin.addCases
      (motive := fun v => Path (L.charMap ((unionTriangulation D m m').vertex v)) x)
      (fun a => (m.path a).cast
        ((congrArg L.charMap (unionTriangulation_vertex_castAdd D m m' a)).trans (D.charMap_i _))
        rfl)
      (fun b => (m'.path b).cast
        ((congrArg L.charMap (unionTriangulation_vertex_natAdd D m m' b)).trans (D.charMap_j _))
        rfl) v

/-- The inclusion of the vertices of the first piece. -/
def Mark.unionInl (v : Fin m.T.numVertices) : Fin (m.union D m').T.numVertices :=
  Fin.castAdd m'.T.numVertices v

/-- The inclusion of the vertices of the second piece. -/
def Mark.unionInr (v : Fin m'.T.numVertices) : Fin (m.union D m').T.numVertices :=
  Fin.natAdd m.T.numVertices v

/-- The inclusion of the first piece is strictly increasing. -/
theorem Mark.strictMono_unionInl : StrictMono (m.unionInl D m') :=
  Fin.strictMono_castAdd _

/-- The inclusion of the second piece is strictly increasing. -/
theorem Mark.strictMono_unionInr : StrictMono (m.unionInr D m') :=
  Fin.strictMono_natAdd _

/-- Every vertex of a union is a vertex of one of the pieces. -/
theorem Mark.union_vertex_cases (v : Fin (m.union D m').T.numVertices) :
    (∃ a, m.unionInl D m' a = v) ∨ ∃ b, m.unionInr D m' b = v :=
  Fin.addCases
    (motive := fun v : Fin (m.T.numVertices + m'.T.numVertices) =>
      (∃ a, Fin.castAdd m'.T.numVertices a = v) ∨ ∃ b, Fin.natAdd m.T.numVertices b = v)
    (fun a => Or.inl ⟨a, rfl⟩) (fun b => Or.inr ⟨b, rfl⟩) v

/-- A vertex of the first piece is none of the second. -/
theorem Mark.unionInl_ne_unionInr (a : Fin m.T.numVertices) (b : Fin m'.T.numVertices) :
    m.unionInl D m' a ≠ m.unionInr D m' b :=
  TriangulationB.castAdd_ne_natAdd a b

/-- The faces of a union are those of the pieces. -/
theorem Mark.mem_union_faces {s : Finset (Fin (m.union D m').T.numVertices)} :
    s ∈ (m.union D m').T.faces ↔
      (∃ t ∈ m.T.faces, t.image (m.unionInl D m') = s) ∨
        ∃ t ∈ m'.T.faces, t.image (m.unionInr D m') = s :=
  mem_unionTriangulation_faces D m m'

/-- A face of the first piece is a face of the union. -/
theorem Mark.image_unionInl_mem {s : Finset (Fin m.T.numVertices)} (h : s ∈ m.T.faces) :
    s.image (m.unionInl D m') ∈ (m.union D m').T.faces :=
  (m.mem_union_faces D m').2 (Or.inl ⟨s, h, rfl⟩)

/-- A face of the second piece is a face of the union. -/
theorem Mark.image_unionInr_mem {s : Finset (Fin m'.T.numVertices)} (h : s ∈ m'.T.faces) :
    s.image (m.unionInr D m') ∈ (m.union D m').T.faces :=
  (m.mem_union_faces D m').2 (Or.inr ⟨s, h, rfl⟩)

/-- The paths of the first piece are those of the union. -/
theorem Mark.union_path_inl (v : Fin m.T.numVertices) :
    ∃ h : M.charMap (m.T.vertex v) =
        L.charMap ((m.union D m').T.vertex (m.unionInl D m' v)),
      (((m.union D m').path (m.unionInl D m' v)).cast h rfl).Homotopic (m.path v) := by
  refine ⟨((congrArg L.charMap (unionTriangulation_vertex_castAdd D m m' v)).trans
    (D.charMap_i _)).symm, ?_⟩
  simp only [Mark.union, Mark.unionInl, Fin.addCases_left]
  exact Path.Homotopic.refl _

/-- The paths of the second piece are those of the union. -/
theorem Mark.union_path_inr (v : Fin m'.T.numVertices) :
    ∃ h : N.charMap (m'.T.vertex v) =
        L.charMap ((m.union D m').T.vertex (m.unionInr D m' v)),
      (((m.union D m').path (m.unionInr D m' v)).cast h rfl).Homotopic (m'.path v) := by
  refine ⟨((congrArg L.charMap (unionTriangulation_vertex_natAdd D m m' v)).trans
    (D.charMap_j _)).symm, ?_⟩
  simp only [Mark.union, Mark.unionInr, Fin.addCases_right]
  exact Path.Homotopic.refl _

variable {G : Type w'} [Group G] (φ : FundamentalGroup.Concat X x ≃* G)

/-- On the first piece the degrees of a union are those of the piece. -/
theorem Mark.union_deg_inl (u v : Fin m.T.numVertices) (h : {u, v} ∈ m.T.faces) :
    (m.union D m').deg φ (m.unionInl D m' u) (m.unionInl D m' v) = m.deg φ u v :=
  edgeDegree_map φ (T' := (m.union D m').T)
    (f := ⟨D.i, D.isLocalDiffeomorph_i.isLocalHomeomorph.continuous⟩)
    (m.strictMono_unionInl D m').injective (fun _ hs => m.image_unionInl_mem D m' hs)
    (unionTriangulation_apply_inl D m m') L.charMap M.charMap (fun a => (D.charMap_i a).symm)
    m.path (m.union D m').path (m.union_path_inl D m') h

/-- On the second piece the degrees of a union are those of the piece. -/
theorem Mark.union_deg_inr (u v : Fin m'.T.numVertices) (h : {u, v} ∈ m'.T.faces) :
    (m.union D m').deg φ (m.unionInr D m' u) (m.unionInr D m' v) = m'.deg φ u v :=
  edgeDegree_map φ (T' := (m.union D m').T)
    (f := ⟨D.j, D.isLocalDiffeomorph_j.isLocalHomeomorph.continuous⟩)
    (m.strictMono_unionInr D m').injective (fun _ hs => m.image_unionInr_mem D m' hs)
    (unionTriangulation_apply_inr D m m') L.charMap N.charMap (fun a => (D.charMap_j a).symm)
    m'.path (m.union D m').path (m.union_path_inr D m') h

end HQFT.StateSum

end
