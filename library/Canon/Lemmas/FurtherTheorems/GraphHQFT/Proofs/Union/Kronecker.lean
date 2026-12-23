/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Restriction
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Marks

/-!
# Matrices of disjoint unions of coloured upright graphs

A refinement with cut arcs of a disjoint union of coloured upright graphs is the disjoint union of
refinements of both.  So its matrix is the Kronecker product of theirs.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightBordism.Part.cutRestriction`: the part of a refinement with cut
  arcs is its restriction to the components.

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.Union.exists_matOf_eq`: the matrix of a refinement of a
  disjoint union.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold Kronecker unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.UprightBordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

section

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M M' N N' L L' : LabelledSurface S φ}

namespace Part

variable {P₀ : UprightBordism M M'} {P : UprightBordism L L'} {i : M.M → L.M} {i' : M'.M → L'.M}
  {E : P₀.Part P i i'} {B : CutBordism L L'} (R : B.upright.Refinement P) (hE : E.IsFull)
  (H : M.IsPart L i) (H' : M'.IsPart L' i') (hi : Injective i) (hi' : Injective i')

theorem notMem_support (v : P₀.space.W) (h : v ∉ (cutting R hE).graph.support) :
    (cutEmbedding R hE).map v ∉ B.graph.support := fun hv =>
  h ((isRestriction (E := E) R).preimage_support.subset hv)

/-- The tracks of the part are those of the refinement. -/
theorem tracksAgree : (cutEmbedding R hE).TracksAgree (notMem_support R hE)
    (fun v => map_cutEmbedding R hE v.1 v.2 _) (tracked R hE H H' hi hi').bordism.colouring
      B.colouring := by
  have h₁ : ∀ {y y' : X} (p : Path x y) (e : y' = y), ∃ h, Path.Homotopic.Quotient.mk p =
      (Path.Homotopic.Quotient.mk (p.cast rfl e)).cast rfl h := by
    rintro y _ p rfl
    exact ⟨rfl, rfl⟩
  have h₂ : ∀ {y y' : X} (p : Path x y) (e : y' = y) {κ : C(I, X)} (h : κ 1 = y') (h' : κ 1 = y),
      Path.Homotopic.Quotient.mk p =
        (Path.Homotopic.Quotient.mk (p.cast rfl e)).trans (along κ h h') := by
    rintro y _ p rfl κ h h'
    rw [along_self, Path.Homotopic.Quotient.trans_refl]
    rfl
  refine CutGraph.Embedding.tracksAgree (fun c => h₁ _ (map_couponBase R hE c)) fun r =>
    ⟨1, (map_strandBase R hE r).symm, ?_, h₂ _ (map_strandBase R hE r) _ _⟩
  exact ((isRestriction (E := E) R).thick_eq r (p := (1 / 2, 1, 1)) (by norm_num [box])).symm

/-- **The part of a refinement with cut arcs** is its restriction to the components. -/
def cutRestriction : (tracked R hE H H' hi hi').bordism.Restriction B i i' where
  part := (cutEmbedding R hE).toPart
  place := (cutEmbedding R hE).map
  isRestriction := isRestriction (E := E) R
  contMDiff := (E.isOntoComponents_comp R).isLocalDiffeomorph.contMDiff
  isPreserving := (E.isOntoComponents_comp R).isPreserving
  map_eq q h h' := map_cutEmbedding R hE q h h'
  colouringIso := (tracksAgree R hE H H' hi hi').colouringIsoOfRefines (refines_cutEmbedding R hE)
    E.agree (tracked R hE H H' hi hi').agree R.agree E.colouringIso
      (tracked R hE H H' hi hi').refinement.colouringIso R.colouringIso
  place_inl m := E.map_place (tracked R hE H H' hi hi').refinement R (refines_cutEmbedding R hE)
    (.inl m)
  place_inr m := E.map_place (tracked R hE H H' hi hi').refinement R (refines_cutEmbedding R hE)
    (.inr m)
  couponTrack_eq _ _ := rfl
  strandTrack_eq _ _ := rfl
  iso_eq := E.strandIso_trans_colourIso (tracked R hE H H' hi hi').refinement R
    (refines_cutEmbedding R hE) (tracksAgree R hE H H' hi hi')

end Part

namespace Union

variable {P₀ : UprightBordism M M'} {P₁ : UprightBordism N N'} {P : UprightBordism L L'}
  {D : M.DisjointUnion N L} {D' : M'.DisjointUnion N' L'} (U : P₀.Union P₁ P D D')

theorem isFull_left : U.left.IsFull where
  exists_arc r hr := by
    obtain ⟨r | r, rfl⟩ := U.surjective_arc r
    · exact ⟨r, rfl⟩
    · exact (U.isCompl_range.disjoint.ne_of_mem (hr zero_mem_box)
        ⟨_, U.right.map_arc r _ zero_mem_box⟩ rfl).elim
  exists_coupon c hc := by
    obtain ⟨c | c, rfl⟩ := U.surjective_coupon c
    · exact ⟨c, rfl⟩
    · exact (U.isCompl_range.disjoint.ne_of_mem (hc zero_mem_box)
        ⟨_, U.right.embedding.map_coupon c _ zero_mem_box⟩ rfl).elim

theorem isFull_right : U.right.IsFull where
  exists_arc r hr := by
    obtain ⟨r | r, rfl⟩ := U.surjective_arc r
    · exact (U.isCompl_range.disjoint.ne_of_mem ⟨_, U.left.map_arc r _ zero_mem_box⟩
        (hr zero_mem_box) rfl).elim
    · exact ⟨r, rfl⟩
  exists_coupon c hc := by
    obtain ⟨c | c, rfl⟩ := U.surjective_coupon c
    · exact (U.isCompl_range.disjoint.ne_of_mem
        ⟨_, U.left.embedding.map_coupon c _ zero_mem_box⟩ (hc zero_mem_box) rfl).elim
    · exact ⟨c, rfl⟩

end Union

end

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] [Nonempty R.Label]
  {hγ : γ.IsGFusion k} [IsIdempotentComplete C] {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  {φ : FundamentalGroup.Concat X x ≃* G}
  {M M' N N' L L' : LabelledSurface (Crossing.structure' hγ.anchor cr) φ}
  {P₀ : UprightBordism M M'} {P₁ : UprightBordism N N'} {P : UprightBordism L L'}
  {D : M.DisjointUnion N L} {D' : M'.DisjointUnion N' L'} (U : P₀.Union P₁ P D D')

include U in
/-- **The matrix of a refinement of a disjoint union** is the Kronecker product of those of
refinements of both parts. -/
theorem Union.exists_matOf_eq (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {B : CutBordism L L'} (F : B.upright.Refinement P) (f : Frame M R) (f' : Frame M' R)
    (g : Frame N R) (g' : Frame N' R) (c : B.Choice (.union D f g) (.union D' f' g')) :
    ∃ (B₀ : CutBordism M M') (B₁ : CutBordism N N') (c₀ : B₀.Choice f f') (c₁ : B₁.Choice g g'),
      Nonempty (B₀.upright.Refinement P₀) ∧ Nonempty (B₁.upright.Refinement P₁) ∧
        (B.matOf c).submatrix (Frame.unionState D' f' g').symm (Frame.unionState D f g).symm =
          B₀.matOf c₀ ⊗ₖ B₁.matOf c₁ := by
  let T₀ := Part.tracked F U.isFull_left D.isPart_i D'.isPart_i D.injective_i D'.injective_i
  let T₁ := Part.tracked F U.isFull_right D.isPart_j D'.isPart_j D.injective_j D'.injective_j
  have h : IsCompl (range (F.toDiffeomorph ∘ U.left.embedding.map))
      (range (F.toDiffeomorph ∘ U.right.embedding.map)) := by
    rw [range_comp, range_comp, ← U.isCompl_range.compl_eq]
    exact (congrArg (IsCompl _) (image_compl_eq F.toDiffeomorph.bijective)).mpr isCompl_compl
  obtain ⟨c₀, c₁, h⟩ := CutBordism.matOf_union f f' (Part.cutRestriction F U.isFull_left
    D.isPart_i D'.isPart_i D.injective_i D'.injective_i) (Part.cutRestriction F U.isFull_right
      D.isPart_j D'.isPart_j D.injective_j D'.injective_j) g g' hc h c
  exact ⟨T₀.bordism, T₁.bordism, c₀, c₁, ⟨T₀.refinement⟩, ⟨T₁.refinement⟩, h⟩

end FurtherTheorems.GraphHQFT.UprightBordism

end
