/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.Colouring
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.Matrix

/-!
# Matrices of graphs on the same lines

Let an upright graph refine another one without new coupons and with the same tracks.  Then both
have the same matrices.

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.strandIso_trans_isoAt`: the isomorphisms of the colours with
  those of the marked points go along.
* `FurtherTheorems.GraphHQFT.CutBordism.matOf_eq_of_track`: the matrices are the same.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutBordism

open UprightGraph.Refinement

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

section Marks

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}
  {B B' : CutBordism M N}

variable (B) in
theorem colourIso_trans_isoId (i : Marks M N) :
    B.upright.colourIso i ≪≫ (S.action.isoId (B.between_tileClass i)).app _ =
      (B.isoAt (B.strandAt i) (B.mark_strandAt i)).symm :=
  S.action.trans_unitIso_trans_isoId _ _ _

variable (F : B'.upright.Refinement B.upright) (hR : Surjective F.refines.coupon)
  (h₁ : ∀ r, (B'.upright.colouring.track r).trans (F.refines.arcClass F.agree rfl) =
    B.upright.colouring.track (F.refines.arc r))

theorem strandIso_trans_isoAt {i : Marks M N} {r' : B'.graph.Strand} {r : B.graph.Strand}
    (hr : F.refines.arc r' = r) {h' : r'.1.1 ∈ B'.graph.cut} {h : r.1.1 ∈ B.graph.cut}
    (hi' : B'.mark (⟨r'.1.1, h'⟩, r'.1.2) = i) (hi : B.mark (⟨r.1.1, h⟩, r.1.2) = i) :
    strandIso (Γ := B.graph) (Δ := B'.graph) F.colouringIso h₁ hr ≪≫ B.isoAt r hi =
      B'.isoAt r' hi' := by
  obtain rfl : B'.strandAt i = r' := hi' ▸ B'.strandAt_mark r' h'
  obtain rfl : B.strandAt i = r := hi ▸ B.strandAt_mark r h
  have key := (S.action.compIso_trans_isoId (B'.between_tileClass i)
    (arcElem_eq_one (Γ := B.graph) (Δ := B'.graph) h₁ hr) (B.between_tileClass i)
    (UprightCobordism.between_mul_arcElem F.refines F.place_eq F.agree i _ _)
    (B'.upright.colourIso i) _).symm.trans ((congrArg
      (· ≪≫ (S.action.isoId (B.between_tileClass i)).app _) (F.compIso_colourIso i)).trans
        (B.colourIso_trans_isoId i))
  have aux : ∀ {A A' A'' : C} {a : A ≅ A''} {b : A' ≅ A''} {s : A' ≅ A}, b.symm ≪≫ s = a.symm →
      s ≪≫ a = b := fun {_ _ _ a b s} h => by
    have : s = b ≪≫ a.symm := by rw [← h, Iso.self_symm_id_assoc]
    rw [this, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  exact aux ((congrArg (· ≪≫ _) (B'.colourIso_trans_isoId i)).symm.trans key)

end Marks

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} {B B' : CutBordism M N}
  (F : B'.upright.Refinement B.upright) (hR : Surjective F.refines.coupon)
  (h₁ : ∀ r, (B'.upright.colouring.track r).trans (F.refines.arcClass F.agree rfl) =
    B.upright.colouring.track (F.refines.arc r))
  (h₂ : ∀ c, (B'.upright.colouring.couponTrack (F.refines.coupon c)).trans
    (F.refines.couponClass F.agree c) = B.upright.colouring.couponTrack c)
  {f : Frame M R} {g : Frame N R}

/-- **A refinement without new coupons and with the same tracks** has the same matrices, for
splittings that correspond. -/
theorem matOf_eq_of_track [Nonempty R.Label] [IsAlgClosed k] [PathConnectedSpace X]
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {D : B.Choice f g} {D' : B'.Choice f g}
    (h : D.split = (partIso (Γ := B.graph) (Δ := B'.graph) hR F.colouringIso h₁ h₂
      F.isPreserving).splits D'.split) : B'.matOf D' = B.matOf D := by
  refine matOf_eq_of_isWhole
    (isWhole_embedding (Γ := B.graph) (Δ := B'.graph) F.refines hR F.isPreserving) F.place_eq
    (tracksAgree (Γ := B.graph) (Δ := B'.graph) hR h₁ h₂ F.isPreserving) _ ?_ hdim h
  intro r _ _ i hr hr'
  exact (congrArg (Iso.symm _ ≪≫ ·) (strandIso_trans_isoAt F h₁ (arc_part_strand (Γ := B.graph)
    (Δ := B'.graph) hR r) hr' hr).symm).trans (Iso.symm_self_id_assoc _ _)

end FurtherTheorems.GraphHQFT.CutBordism

end
