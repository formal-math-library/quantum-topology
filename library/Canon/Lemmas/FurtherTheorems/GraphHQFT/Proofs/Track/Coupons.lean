/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.Paths
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Lines.Recolour
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Marks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.CouponIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.CouponTracks

/-!
# The matrix of a graph for other tracks of the coupons

## Main definitions

* `FurtherTheorems.GraphHQFT.CutBordism.withCouponTracks`: a graph between coloured surfaces with other
  tracks of the coupons.

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.matOf_withCouponTracks`: it has the same matrices.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutBordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

section Tracks

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G} {M N : LabelledSurface S φ}
  (B : CutBordism M N) (T : ∀ c, Path x (B.map (B.graph.couponBase c)))

/-- **The graph with other tracks of the coupons**, whose morphisms are moved. -/
def withCouponTracks : CutBordism M N :=
  B.recolour (B.colouring.withCouponTracks T) (B.colouring.couponTracksIso T) fun _ _ => .refl _

theorem colourIso_withCouponTracks (r : B.graph.Strand) (h : r.1.1 ∈ B.graph.cut) :
    (B.withCouponTracks T).colourIso r h = B.colourIso r h :=
  (congrArg (· ≪≫ _) (Iso.symm_self_id _)).trans (Iso.refl_trans _)

end Tracks

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] [Nonempty R.Label]
  {hγ : γ.IsGFusion k} [IsIdempotentComplete C] {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ} (B : CutBordism M N)
  (T : ∀ c, Path x (B.map (B.graph.couponBase c))) {f : Frame M R} {g : Frame N R}

/-- **The matrix does not see the tracks of the coupons.** -/
theorem matOf_withCouponTracks (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {D : B.Choice f g} {D' : (B.withCouponTracks T).Choice f g} (h : D'.split = D.split) :
    (B.withCouponTracks T).matOf D' = B.matOf D := by
  ext j i
  let _ := Fintype.ofFinite f.Tri
  have hs : (B.withCouponTracks T).slits i.2 j.2 = B.slits i.2 j.2 :=
    funext₂ fun r hr => congrArg (SlitMap.ofIso · _) (B.colourIso_withCouponTracks T r hr)
  refine congrArg (i.1.norm * ·) ?_
  rw [h, hs]
  exact B.toColouredCutGraph.value_withCouponTracks T D.split (B.slits i.2 j.2) hc
    (by rintro (t | t) q; exacts [B.mem_boundary _, B.mem_boundary _])
    (B.isRegular_region f g D.path) D.path_corner D'.path_corner
    (by
      rintro (t | t) l hq
      exacts [(D'.path_inl (f.off t (stdSimplex.vertex l)) hq).trans
          (D.path_inl (f.off t (stdSimplex.vertex l)) hq).symm,
        (D'.path_inr (g.off t (stdSimplex.vertex l)) hq).trans
          (D.path_inr (g.off t (stdSimplex.vertex l)) hq).symm])
    fun χ χ' s s' hχ hs => congrArg₂ (· * ·)
      (Region.frozen_eq _ _ _ (fun t => hχ (.inr t)) fun t => hs (.inr t))
      (Region.frozen_eq _ _ _ (fun t => hχ (.inl t)) fun t => hs (.inl t))

end FurtherTheorems.GraphHQFT.CutBordism

end
