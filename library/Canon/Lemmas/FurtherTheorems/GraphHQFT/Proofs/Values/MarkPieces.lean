/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Existence.UnionCol
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.MarkPath

/-!
# Marks of disjoint unions

The triangles of a mark of a disjoint union are those of the marks of the pieces, with the same
paths to the base point and the same colourings.

## Main definitions

* `FurtherTheorems.GraphHQFT.unionTri`: the triangles.

## Main results

* `FurtherTheorems.GraphHQFT.markPath_union_inl`, `markPath_union_inr`: the paths.
* `FurtherTheorems.GraphHQFT.label_unionTri_inl`, `label_unionTri_inr`: the labels of a colouring.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {M N L : XManifold.{0} X x 2}
  (D : M.DisjointUnion N L) (a : Mark x M) (b : Mark x N)

/-- The triangles of a union of marks are those of the marks. -/
def unionTri : a.T.Simplex 2 ⊕ b.T.Simplex 2 ≃ (a.union D b).T.Simplex 2 :=
  TriangulationB.Simplex.sumEquiv (T₁ := a.T) (T₂ := b.T)

theorem unionTri_inl_apply (r : a.T.Simplex 2) (q : stdSimplex ℝ (Fin 3)) :
    (unionTri D a b (.inl r)).toSingular q = D.i (r.toSingular q) :=
  congrArg (unionHomeomorph D) (TriangulationB.Simplex.sumInl_toSingular (T₂ := b.T) r q)

theorem unionTri_inr_apply (r : b.T.Simplex 2) (q : stdSimplex ℝ (Fin 3)) :
    (unionTri D a b (.inr r)).toSingular q = D.j (r.toSingular q) :=
  congrArg (unionHomeomorph D) (TriangulationB.Simplex.sumInr_toSingular (T₁ := a.T) r q)

theorem cast_somePath {y y' : X} (h : y = y') (j : Joined y x) (j' : Joined y' x) :
    j.somePath = j'.somePath.cast h rfl := by
  subst h
  rfl

theorem markPath_union_inl (p : M.M) :
    markPath (a.union D b) (D.i p) = (markPath a p).cast (D.charMap_i p) rfl := by
  by_cases hp : ∃ v, a.T.vertex v = p
  · obtain ⟨v, rfl⟩ := hp
    rw [markPath_vertex]
    refine (markPath_eq (a.union D b) (unionTriangulation_vertex_castAdd D a b v)).trans ?_
    simp only [Mark.union, Fin.addCases_left]
    rfl
  · have hp' : ¬ ∃ v, (a.union D b).T.vertex v = D.i p := fun ⟨v, hv⟩ => by
      obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := a.union_vertex_cases D b v
      · exact hp ⟨v, D.injective_i ((unionTriangulation_vertex_castAdd D a b v).symm.trans hv)⟩
      · exact disjoint_left.1 D.isCompl_range.disjoint ⟨p, rfl⟩
          ⟨b.T.vertex v, (unionTriangulation_vertex_natAdd D a b v).symm.trans hv⟩
    rw [markPath, markPath, dif_neg hp, dif_neg hp']
    exact cast_somePath _ _ _

theorem markPath_union_inr (p : N.M) :
    markPath (a.union D b) (D.j p) = (markPath b p).cast (D.charMap_j p) rfl := by
  by_cases hp : ∃ v, b.T.vertex v = p
  · obtain ⟨v, rfl⟩ := hp
    rw [markPath_vertex]
    refine (markPath_eq (a.union D b) (unionTriangulation_vertex_natAdd D a b v)).trans ?_
    simp only [Mark.union, Fin.addCases_right]
    rfl
  · have hp' : ¬ ∃ v, (a.union D b).T.vertex v = D.j p := fun ⟨v, hv⟩ => by
      obtain ⟨v, rfl⟩ | ⟨v, rfl⟩ := a.union_vertex_cases D b v
      · exact disjoint_left.1 D.isCompl_range.disjoint
          ⟨a.T.vertex v, (unionTriangulation_vertex_castAdd D a b v).symm.trans hv⟩ ⟨p, rfl⟩
      · exact hp ⟨v, D.injective_j ((unionTriangulation_vertex_natAdd D a b v).symm.trans hv)⟩
    rw [markPath, markPath, dif_neg hp, dif_neg hp']
    exact cast_somePath _ _ _

theorem vertex_unionTri_inl (r : a.T.Simplex 2) (i : Fin 3) :
    (unionTri D a b (.inl r)).vertex i = a.unionInl D b (r.vertex i) :=
  TriangulationB.Simplex.sumInl_vertex (T₂ := b.T) r i

theorem vertex_unionTri_inr (r : b.T.Simplex 2) (i : Fin 3) :
    (unionTri D a b (.inr r)).vertex i = a.unionInr D b (r.vertex i) :=
  TriangulationB.Simplex.sumInr_vertex (T₁ := a.T) r i

section Colouring

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ) (c : (a.union D b).Col φ R)

theorem label_unionTri_inl (r : a.T.Simplex 2) (i : Fin 3) :
    (markColouring (a.union D b) φ R c).label (unionTri D a b (.inl r)) i =
      (markColouring a φ R (a.unionColEquiv D b φ R c).1).label r i := by
  refine Eq.trans (congrArg ((a.union D b).label φ R c.1) (Subtype.ext (Prod.ext ?_ ?_)))
    (Mark.restrictCol_label (a.isOrdEmbedding_unionInl D b)
      (fun e => a.union_deg_inl D b φ _ _ e.2.2) c (markEdge r i)).symm
  exacts [vertex_unionTri_inl D a b r _, vertex_unionTri_inl D a b r _]

theorem state_unionTri_inl (r : a.T.Simplex 2) :
    (markColouring (a.union D b) φ R c).state (unionTri D a b (.inl r)) =
      (markColouring a φ R (a.unionColEquiv D b φ R c).1).state r := by
  refine Eq.trans (Mark.col_triangle_congr c (Prod.ext ?_ (Prod.ext ?_ ?_)))
    (Mark.restrictCol_triangle (a.isOrdEmbedding_unionInl D b)
      (fun e => a.union_deg_inl D b φ _ _ e.2.2) c (markTriangle r)).symm
  exacts [vertex_unionTri_inl D a b r _, vertex_unionTri_inl D a b r _,
    vertex_unionTri_inl D a b r _]

theorem label_unionTri_inr (r : b.T.Simplex 2) (i : Fin 3) :
    (markColouring (a.union D b) φ R c).label (unionTri D a b (.inr r)) i =
      (markColouring b φ R (a.unionColEquiv D b φ R c).2).label r i := by
  refine Eq.trans (congrArg ((a.union D b).label φ R c.1) (Subtype.ext (Prod.ext ?_ ?_)))
    (Mark.restrictCol_label (a.isOrdEmbedding_unionInr D b)
      (fun e => a.union_deg_inr D b φ _ _ e.2.2) c (markEdge r i)).symm
  exacts [vertex_unionTri_inr D a b r _, vertex_unionTri_inr D a b r _]

theorem state_unionTri_inr (r : b.T.Simplex 2) :
    (markColouring (a.union D b) φ R c).state (unionTri D a b (.inr r)) =
      (markColouring b φ R (a.unionColEquiv D b φ R c).2).state r := by
  refine Eq.trans (Mark.col_triangle_congr c (Prod.ext ?_ (Prod.ext ?_ ?_)))
    (Mark.restrictCol_triangle (a.isOrdEmbedding_unionInr D b)
      (fun e => a.union_deg_inr D b φ _ _ e.2.2) c (markTriangle r)).symm
  exacts [vertex_unionTri_inr D a b r _, vertex_unionTri_inr D a b r _,
    vertex_unionTri_inr D a b r _]

end Colouring

end FurtherTheorems.GraphHQFT

end
