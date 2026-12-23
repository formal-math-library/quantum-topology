/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.Whole
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Composite

/-!
# The matrices of graphs on the same lines

A coloured graph between surfaces is embedded onto another one, with the surfaces, the tracks and
the colours.  Then both have the same matrices.

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.matOf_eq_of_isWhole`
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutBordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

section Mark

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}
  {P P' : CutBordism M N} {F : P.graph.Embedding P'.graph}
  (hplace : ∀ m, F.map (P.place m) = P'.place m)

include hplace in
/-- The strands at a marked point are the same. -/
theorem mark_strand {r : P.graph.Strand} (hr : r.1.1 ∈ P.graph.cut)
    (h : (F.strand r).1.1 ∈ P'.graph.cut) :
    P'.mark (⟨(F.strand r).1.1, h⟩, (F.strand r).1.2) = P.mark (⟨r.1.1, hr⟩, r.1.2) := by
  have h' : F.arc r.1.1 r.1.2 ∈ P'.graph.cut := by
    rwa [CutGraph.Part.strand, CutGraph.strand_fst] at h
  have key : (F.strand r).1 = (F.arc r.1.1 r.1.2, r.1.2) := by
    rw [CutGraph.Part.strand, CutGraph.strand, dif_pos h']
  refine mark_eq Gluing.middle_mem (Eq.trans ?_ (hplace _))
  rw [P.tile_eq _ _ Gluing.middle_mem, F.map_tile _ _ h' _ Gluing.middle_mem.1 _
    Gluing.middle_mem.2]
  exact congrArg (fun i : P'.graph.Arc × Bool => P'.graph.tile i.1 i.2 (1 / 2, 0)) key

end Mark

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ}

section Choice

variable {B : CutBordism M N} {f : Frame M R} {g : Frame N R} (D : B.Choice f g)
  {q : B.space.W} (hq : q ∈ B.graph.supportᶜ)

theorem Choice.homotopic_inl {m : M.Off} (h : B.place (.inl m.1) = q) :
    (D.path ⟨q, hq⟩).Homotopic ((f.path m).cast (B.map_eq_inl h) rfl) := by
  subst h
  exact D.path_inl m hq

theorem Choice.homotopic_inr {m : N.Off} (h : B.place (.inr m.1) = q) :
    (D.path ⟨q, hq⟩).Homotopic ((g.path m).cast (B.map_eq_inr h) rfl) := by
  subst h
  exact D.path_inr m hq

end Choice

variable {B B' : CutBordism M N}
  {F : B.graph.Embedding B'.graph} (hF : F.IsWhole)
  (hplace : ∀ m, F.map (B.place m) = B'.place m)
  {hs : ∀ v ∉ B.graph.support, F.map v ∉ B'.graph.support}
  {hg : ∀ v, B'.map (F.offMap hs v) = B.map v}
  (hu : F.TracksAgree hs hg B.colouring B'.colouring)
  (E : F.toPart.ColouringIso B.colouring B'.colouring)
  (hE : ∀ r {h h' i} (hr : B.mark (⟨r.1.1, h⟩, r.1.2) = i)
    (hr' : B'.mark (⟨(F.strand r).1.1, h'⟩, (F.strand r).1.2) = i),
      E.iso r ≪≫ B'.isoAt _ hr' = B.isoAt r hr) {f : Frame M R} {g : Frame N R}

include hF hplace hu E hE in
/-- **Graphs on the same lines have the same matrices.** -/
theorem matOf_eq_of_isWhole [Nonempty R.Label]
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {D : B.Choice f g} {D' : B'.Choice f g}
    (hD : D.split = E.splits D'.split) : B'.matOf D' = B.matOf D := by
  ext j i
  let _ := Fintype.ofFinite f.Tri
  have htri : Sum.elim (B'.inTri f) (B'.outTri g) =
      fun t => F.map.comp (Sum.elim (B.inTri f) (B.outTri g) t) := by
    refine funext fun t => ?_
    rcases t with t | t <;> exact ContinuousMap.ext fun q => (hplace _).symm
  have hP := B'.isRegular_region f g D'.path
  rw [htri] at hP
  have key := ColouredCutGraph.value_eq hF E (D := D'.split) (m := B'.slits i.2 j.2)
    (m' := B.slits i.2 j.2) ?_ hu (B.isRegular_region f g D.path) hP ?_ D.path_corner
    D'.path_corner ?_ hdim (Φ := fun χ s =>
      (B.region (Sum.elim (B.inTri f) (B.outTri g)) D.path).frozen (.inr ∘ .inr) j.1 χ s *
        (B.region (Sum.elim (B.inTri f) (B.outTri g)) D.path).frozen (.inr ∘ .inl) i.1 χ s) ?_
  · change B'.entry _ _ _ _ _ _ _ = B.entry _ _ _ _ _ _ _
    rw [hD]
    refine congrArg (i.1.norm * ·) (Eq.trans ?_ key)
    rw [htri]
    rfl
  · intro r hr h
    rw [B.slits_eq _ _ rfl, B'.slits_eq _ _ (mark_strand hplace hr h), SlitMap.ofIso_ofIso, hE]
  · rintro (t | t) q
    exacts [hplace (.inl (f.tri t q)) ▸ B'.mem_boundary _,
      hplace (.inr (g.tri t q)) ▸ B'.mem_boundary _]
  · rintro ⟨v, hv⟩ ⟨t | t, l, h⟩
    · have e : B.place (.inl (f.off t (stdSimplex.vertex l)).1) = v := h
      exact homotopic_cast _ _ (D.homotopic_inl hv e)
        (D'.homotopic_inl (hs v hv) ((hplace _).symm.trans (congrArg F.map e))) _
    · have e : B.place (.inr (g.off t (stdSimplex.vertex l)).1) = v := h
      exact homotopic_cast _ _ (D.homotopic_inr hv e)
        (D'.homotopic_inr (hs v hv) ((hplace _).symm.trans (congrArg F.map e))) _
  · exact fun χ χ' s s' hχ hs => congrArg₂ (· * ·)
      (Region.frozen_eq _ _ _ (fun t => hχ (.inr t)) fun t => hs (.inr t))
      (Region.frozen_eq _ _ _ (fun t => hχ (.inl t)) fun t => hs (.inl t))

end FurtherTheorems.GraphHQFT.CutBordism

end
