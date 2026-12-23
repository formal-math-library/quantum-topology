/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Relative.CollarNatural
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The collar of a disjoint union of marks

The collar of a disjoint union is the disjoint union of the collars, so its value is the
Kronecker product of their values (`HQFT.StateSum.Mark.collarValue_union`).
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex CollarVertex
open scoped Manifold Kronecker

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {M N L : XManifold.{u} X x 2}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)

variable (D : M.DisjointUnion N L) (a : Mark x M) (b : Mark x N)

/-- The faces of a union are as many as those of the pieces together. -/
theorem Mark.ncard_union_faces :
    (a.union D b).T.faces.ncard = a.T.faces.ncard + b.T.faces.ncard := by
  have h : (a.union D b).T.faces = Finset.image (a.unionInl D b) '' a.T.faces ∪
      Finset.image (a.unionInr D b) '' b.T.faces := Set.ext fun s =>
    (a.mem_union_faces D b).trans Iff.rfl
  rw [h, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Finset.image_injective (a.strictMono_unionInl D b).injective),
    Set.ncard_image_of_injective _ (Finset.image_injective (a.strictMono_unionInr D b).injective)]
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, -, hts⟩
  obtain ⟨u, hu⟩ := a.T.nonempty_of_mem s hs
  obtain ⟨v, -, hv⟩ := Finset.mem_image.1
    (hts.symm ▸ Finset.mem_image_of_mem _ hu : a.unionInl D b u ∈ t.image (a.unionInr D b))
  exact a.unionInl_ne_unionInr D b u v hv.symm

/-- The collar of a union is the union of the collars. -/
theorem Mark.isGluing_collar_union :
    IsGluing (U := Fin 0) (⊥ : PreAbstractSimplicialComplex (Fin 0)) a.collarComplex
      b.collarComplex (a.union D b).collarComplex Fin.elim0 Fin.elim0
      (CollarVertex.map (a.unionInl D b) (a.unionInl D b))
      (CollarVertex.map (a.unionInr D b) (a.unionInr D b)) where
  left₀ := ⟨fun u => u.elim0, fun u => u.elim0, fun s hs => hs.elim⟩
  right₀ := ⟨fun u => u.elim0, fun u => u.elim0, fun s hs => hs.elim⟩
  left := Mark.isOrdEmbedding_collar (a.isOrdEmbedding_unionInl D b)
  right := Mark.isOrdEmbedding_collar (a.isOrdEmbedding_unionInr D b)
  comm u := u.elim0
  exists_mem t ht := by
    obtain ⟨σ, hσ, hb, htop, hc⟩ := exists_subset_of_mem_collar ht
    rcases (a.mem_union_faces D b).1 hσ with ⟨σ₀, hσ₀, rfl⟩ | ⟨σ₀, hσ₀, rfl⟩
    · exact Or.inl (Mark.exists_image_eq_collar (a.isOrdEmbedding_unionInl D b) ht hσ₀ hb
        (by simpa using htop) hc)
    · exact Or.inr (Mark.exists_image_eq_collar (a.isOrdEmbedding_unionInr D b) ht hσ₀ hb
        (by simpa using htop) hc)
  inter t₁ ht₁ t₂ _ h := by
    exfalso
    obtain ⟨p, hp⟩ := (isRelLowerSet_faces _ ht₁).1
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem _ hp :
      CollarVertex.map (a.unionInl D b) (a.unionInl D b) p ∈
        t₂.image (CollarVertex.map (a.unionInr D b) (a.unionInr D b)))
    have hne := fun u v => (a.unionInl_ne_unionInr D b u v).symm
    rcases p with v | u | τ <;> rcases q with v' | u' | τ' <;>
      simp [CollarVertex.map, hne] at hq
    obtain ⟨u, hu⟩ := τ.2
    have hm : a.unionInl D b u ∈ τ'.1.image (a.unionInr D b) := by
      rw [show τ'.1.image (a.unionInr D b) = τ.1.image (a.unionInl D b) from hq]
      exact Finset.mem_image_of_mem _ hu
    obtain ⟨v, -, hv⟩ := Finset.mem_image.1 hm
    exact hne _ _ hv
  card_le s hs := hs.elim

/-- **The value of the collar of a disjoint union is the Kronecker product of the values.** -/
theorem Mark.collarValue_union :
    ((a.union D b).collarValue φ R).submatrix (a.unionColEquiv D b φ R).symm
        (a.unionColEquiv D b φ R).symm = a.collarValue φ R ⊗ₖ b.collarValue φ R := by
  classical
  funext p₁ p₀
  obtain ⟨c₁, rfl⟩ := (a.unionColEquiv D b φ R).surjective p₁
  obtain ⟨c₀, rfl⟩ := (a.unionColEquiv D b φ R).surjective p₀
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]
  have hdl : ∀ u v, {u, v} ∈ a.T.faces →
      (a.union D b).deg φ (a.unionInl D b u) (a.unionInl D b v) = a.deg φ u v :=
    fun u v h => a.union_deg_inl D b φ u v h
  have hdr : ∀ u v, {u, v} ∈ b.T.faces →
      (a.union D b).deg φ (a.unionInr D b u) (a.unionInr D b v) = b.deg φ u v :=
    fun u v h => a.union_deg_inr D b φ u v h
  have hP : ∀ {M' : XManifold.{u} X x 2} {m : Mark x M'}
      {g : Fin m.T.numVertices → Fin (a.union D b).T.numVertices}, Function.Injective g →
      (∀ r, g ∘ r ∈ (a.union D b).negativeTriangles ↔ r ∈ m.negativeTriangles) →
      ∀ w, CollarVertex.map g g ∘ w ∈ collarOrderings id (a.union D b).negativeTriangles ↔
        w ∈ collarOrderings id m.negativeTriangles := fun {M' m g} hg hneg w => by
    refine (map_comp_mem_collarOrderings_iff (ι := id) hg hg (fun _ => rfl) _ w).trans ?_
    rw [show {r | g ∘ r ∈ (a.union D b).negativeTriangles} = m.negativeTriangles from Set.ext hneg]
  simp only [Mark.collarValue]
  rw [_root_.StateSum.positionalSum_eq_mul (Mark.isGluing_collar_union D a b) rfl
    (Q₁ := ∅) (Q₂ := ∅) (P₁ := collarOrderings id a.negativeTriangles)
    (P₂ := collarOrderings id b.negativeTriangles)
    (de₁ := a.collarEdgeWeight φ R (a.unionFst D b φ R c₀) (a.unionFst D b φ R c₁))
    (de₂ := b.collarEdgeWeight φ R (a.unionSnd D b φ R c₀) (a.unionSnd D b φ R c₁))
    (wt₁ := a.collarTriangleWeight φ R (a.unionFst D b φ R c₀) (a.unionFst D b φ R c₁))
    (wt₂ := b.collarTriangleWeight φ R (a.unionSnd D b φ R c₀) (a.unionSnd D b φ R c₁))
    (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    (fun σ => hP (a.strictMono_unionInl D b).injective
      (a.unionInl_mem_negativeTriangles_iff D b) _)
    (fun σ => hP (a.strictMono_unionInr D b).injective
      (a.unionInr_mem_negativeTriangles_iff D b) _)
    (fun e => (Mark.collarEdgeWeight_map (a.isOrdEmbedding_unionInl D b) hdl c₀ c₁ e).symm)
    (fun e => (Mark.collarEdgeWeight_map (a.isOrdEmbedding_unionInr D b) hdr c₀ c₁ e).symm)
    (fun t =>
      (Mark.collarTriangleWeight_map (a.isOrdEmbedding_unionInl D b) hdl c₀ c₁ t).symm)
    (fun t =>
      (Mark.collarTriangleWeight_map (a.isOrdEmbedding_unionInr D b) hdr c₀ c₁ t).symm)
    (a.finite_support_collarTerm φ R _ _ _) (b.finite_support_collarTerm φ R _ _ _)]
  change (PivotalCategoryB.categoryDim k (R.S 1))⁻¹ ^
      ((a.union D b).T.numVertices + (a.union D b).T.faces.ncard) * _ = _
  rw [Mark.ncard_union_faces, show (a.union D b).T.numVertices + (a.T.faces.ncard + b.T.faces.ncard) =
    (a.T.numVertices + a.T.faces.ncard) + (b.T.numVertices + b.T.faces.ncard) from
      by show a.T.numVertices + b.T.numVertices + _ = _; omega, pow_add]
  show _ = (_ * _) * (_ * _)
  ring!

end HQFT.StateSum

end
