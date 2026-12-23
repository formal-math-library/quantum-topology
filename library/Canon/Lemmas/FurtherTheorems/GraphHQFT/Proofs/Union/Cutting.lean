/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Kernel.CutExists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Colours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Upright
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Part
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Upright.Union

/-!
# Parts of refinements with cut arcs

A coloured upright graph lies on some components of the manifold of another one.  The part of a
refinement of the larger graph on these components is a refinement of the smaller one, and it has
the tracks of the larger refinement.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightBordism.Part.IsFull`: all arcs and coupons on the components are in
  the part.
* `FurtherTheorems.GraphHQFT.UprightBordism.Part.cutting`: the part of a refinement with cut arcs.
* `FurtherTheorems.GraphHQFT.UprightBordism.Part.cutEmbedding`: its embedding.
* `FurtherTheorems.GraphHQFT.UprightBordism.Part.tracked`: the part with the tracks of the refinement.

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.Part.refines_cutEmbedding`: this embedding is that of the
  upright graphs.
-/

open Set Function CategoryTheory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT.RibbonGraph (level_mem)
open FieldTheoryResults.SurgeryHQFT (box)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- Classes of paths in the image of a simply connected space, for two names of the data. -/
theorem along_heq {K : Type*} [TopologicalSpace K] [SimplyConnectedSpace K] {κ κ' : C(K, X)}
    (h : ∀ t, κ t = κ' t) {s t s' t' : K} (hs : s = s') (ht : t = t') {y z y' z' : X} (hy : κ s = y)
    (hz : κ t = z) (hy' : κ' s' = y') (hz' : κ' t' = z') : along κ hy hz ≍ along κ' hy' hz' := by
  obtain rfl : κ = κ' := ContinuousMap.ext h
  subst hs ht hy hz hy' hz'
  rfl

/-- Composites of classes of paths, for two names of the points. -/
theorem trans_heq {a b c a' b' c' : X} (ha : a = a') (hb : b = b') (hc : c = c')
    {p : Path.Homotopic.Quotient a b} {q : Path.Homotopic.Quotient b c}
    {p' : Path.Homotopic.Quotient a' b'} {q' : Path.Homotopic.Quotient b' c'} (hp : p ≍ p')
    (hq : q ≍ q') : p.trans q ≍ p'.trans q' := by
  subst ha hb hc hp hq
  rfl

section Maps

variable {V V' W W' : HQFT.Cobordism.{0} 2} {Γ : UprightGraph V} {Υ : UprightGraph W}
  {A : CutGraph V'} {B : CutGraph W'} {F : Γ.Embedding Υ} {F' : A.Embedding B} {j₀ : V.W → V'.W}
  {j₁ : W.W → W'.W} {R₀ : A.toUpright.Refinement Γ j₀} {R₁ : B.toUpright.Refinement Υ j₁}
  {g : C(↥Γ.supportᶜ, X)} {h : C(↥Υ.supportᶜ, X)} {g₀ : C(↥A.supportᶜ, X)} {g₁ : C(↥B.supportᶜ, X)}

/-- The maps off refinements with cut arcs agree if those off the upright graphs do. -/
theorem CutGraph.Embedding.Refines.map_eq (hF : CutGraph.Embedding.Refines F F' R₀ R₁)
    (hg : UprightGraph.Refinement.Agree F.map h g)
    (hR₀ : UprightGraph.Refinement.Agree j₀ (A.uprightMap g₀) g)
    (hR₁ : UprightGraph.Refinement.Agree j₁ (B.uprightMap g₁) h) (hj : Surjective j₀) (q : V'.W)
    (hq : q ∈ A.supportᶜ) (hq' : F'.map q ∈ B.supportᶜ) : g₁ ⟨F'.map q, hq'⟩ = g₀ ⟨q, hq⟩ := by
  obtain ⟨w, rfl⟩ := hj q
  have hw : w ∈ Γ.supportᶜ := fun hw =>
    hq (A.support_toUpright.subset (R₀.mapsTo_support hw))
  have hw' : F.map w ∈ Υ.supportᶜ := fun hw =>
    hq' (hF.map_comp w ▸ B.support_toUpright.subset (R₁.mapsTo_support hw))
  obtain ⟨_, e₀⟩ := CutGraph.exists_uprightMap_eq (g := g₀)
    ⟨_, fun h => hq (A.support_toUpright.subset h)⟩ rfl
  obtain ⟨_, e₁⟩ := CutGraph.exists_uprightMap_eq (g := g₁)
    ⟨_, fun h => hq' (B.support_toUpright.subset h)⟩ rfl
  exact e₁.symm.trans ((hR₁ _ ⟨_, hw'⟩ (hF.map_comp w)).trans ((hg _ ⟨w, hw⟩ rfl).trans
    ((hR₀ _ ⟨w, hw⟩ rfl).symm.trans e₀)))

end Maps

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {φ : FundamentalGroup.Concat X x ≃* G} {M M' L L' : LabelledSurface S φ} {i : M.M → L.M}
  {i' : M'.M → L'.M}

/-- The chosen tracks of the marked points of parts. -/
theorem markTrack_heq (H : M.IsPart L i) (H' : M'.IsPart L' i') (hi : Injective i)
    (hi' : Injective i') {a : Marks M M'} {b : Marks L L'}
    (h : markTile b (1 / 2, 0) = (markTile a (1 / 2, 0)).map i i') :
    markPoint a = markPoint b ∧ markTrack a ≍ markTrack b := by
  have key : ∀ {M L : LabelledSurface S φ} {i : M.M → L.M} (H : M.IsPart L i) (_ : Injective i)
      (a : Fin M.marks), M.charMap.1 (M.pushed a) = L.charMap.1 (L.pushed (H.mark a)) :=
    fun {M L i} H hi a => (H.1 _ (H.notMem hi (M.pushed a))).symm.trans
      (congrArg L.charMap.1 (Subtype.ext (H.tile_mark a ⟨by norm_num, by norm_num⟩).symm))
  rcases a with a | a <;> rcases b with b | b
  · obtain rfl := H.eq_mark (Sum.inl_injective h)
    exact ⟨key H hi a, (H.image_track_heq hi a).symm⟩
  · exact (Sum.inr_ne_inl h).elim
  · exact (Sum.inl_ne_inr h).elim
  · obtain rfl := H'.eq_mark (Sum.inr_injective h)
    exact ⟨key H' hi' a, (H'.image_track_heq hi' a).symm⟩

namespace UprightBordism.Part

variable {P₀ : UprightBordism M M'} {P : UprightBordism L L'} (E : P₀.Part P i i')

theorem isOntoComponents : IsOntoComponents E.embedding.map :=
  ⟨E.isLocalDiffeomorph, E.embedding.injective_map, E.isPreserving⟩

/-- The marked points at the ends of an arc. -/
theorem markTile_eq {a : Marks M M'} {b : Marks L L'}
    (hr : E.embedding.arc (P₀.arcAt a) = P.arcAt b) (he : markEnd b = markEnd a) :
    markTile b (1 / 2, 0) = (markTile a (1 / 2, 0)).map i i' := by
  refine P.injective_place ?_
  rw [← E.place_eq, P.tile_eq _ _ mid_mem_unitTile, P₀.tile_eq _ _ mid_mem_unitTile, ← hr, he]
  exact (E.map_arc _ _ ⟨mid_mem_unitTile.1, level_mem _, mid_mem_unitTile.2⟩).symm

/-- **All arcs and coupons on the components** are in the part. -/
structure IsFull : Prop where
  exists_arc : ∀ r, MapsTo (P.graph.arc r) box (range E.embedding.map) →
    ∃ r', E.embedding.arc r' = r
  exists_coupon : ∀ c, MapsTo (P.graph.coupon c) box (range E.embedding.map) →
    ∃ c', E.embedding.coupon c' = c

variable {B : CutBordism L L'} (R : B.upright.Refinement P)

theorem isOntoComponents_comp :
    IsOntoComponents (V := P₀.space) (W := B.space) (R.toDiffeomorph ∘ E.embedding.map) where
  isLocalDiffeomorph v := (E.isLocalDiffeomorph v).comp _ _ (R.toDiffeomorph.isLocalDiffeomorph _)
  injective := R.toDiffeomorph.injective.comp E.embedding.injective_map
  isPreserving := R.isPreserving.comp E.isPreserving
    (fun w => (R.toDiffeomorph.contMDiff w).mdifferentiableAt (by simp))
    fun v => (E.isLocalDiffeomorph v).mdifferentiableAt (by simp)

/-- The part of a refinement, as an upright graph. -/
def uprightPart : UprightGraph P₀.space :=
  B.graph.toUpright.restrict (E.isOntoComponents_comp R)

/-- It is the part on the components. -/
def uprightRestriction : (E.uprightPart R).Restriction B.graph.toUpright
    (R.toDiffeomorph ∘ E.embedding.map) :=
  UprightGraph.restriction _ _

variable {E} (hE : E.IsFull)

/-- The smaller graph is the part of the larger one. -/
def IsFull.restriction : P₀.graph.Restriction P.graph E.embedding.map where
  arc := E.embedding.arc
  coupon := E.embedding.coupon
  size_eq := E.embedding.size_eq
  leg_eq := E.embedding.leg_eq
  arc_eq := E.map_arc
  coupon_eq := E.embedding.map_coupon
  exists_arc := hE.exists_arc
  exists_coupon := hE.exists_coupon

/-- The part of the refinement refines the smaller graph. -/
def uprightRefinement : (E.uprightPart R).Refinement P₀.graph id :=
  hE.restriction.refinement E.isOntoComponents R.refines (E.isOntoComponents_comp R)

/-- Both have the same ends on the boundary. -/
theorem arc_end (r : (E.uprightPart R).Arc) (e : Bool) (hr : r ∉ range ((E.uprightPart R).leg !e))
    (q : ℝ × ℝ) (hq : q ∈ unitTile) : (E.uprightPart R).arc r (q.1, level e, q.2) =
      P₀.graph.arc ((uprightRefinement R hE).arc r) (q.1, level e, q.2) := by
  have hb : (q.1, level e, q.2) ∈ box := ⟨hq.1, level_mem e, hq.2⟩
  have H := E.isOntoComponents_comp R
  obtain ⟨b, hb', rfl⟩ := B.upright.exists_arcAt _ e
    (mt ((E.uprightRestriction R).arc_mem_range_iff H).1 hr)
  refine H.injective (((E.uprightRestriction R).arc_eq r _ hb).trans (Eq.trans ?_
    (congrArg R.toDiffeomorph (E.map_arc _ _ hb)).symm))
  refine Eq.trans ?_ (congrArg (fun r => R.toDiffeomorph (P.graph.arc r _))
    (hE.restriction.arc_refinement E.isOntoComponents R.refines H r).symm)
  have h₁ := UprightCobordism.arc_arcAt R.refines R.place_eq b
  rw [hb'] at h₁
  exact (congrArg (fun r => B.graph.toUpright.arc r _) hb').symm.trans
    ((B.upright.tile_eq b q hq).symm.trans ((R.place_eq _).symm.trans
      ((congrArg R.toDiffeomorph (P.tile_eq b q hq)).trans
        (congrArg (fun r => R.toDiffeomorph (P.graph.arc r _)) h₁.symm))))

/-- **The part of a refinement with cut arcs** refines the smaller graph. -/
def cutting : P₀.toUprightCobordism.Cutting :=
  .ofTied (B.graph.isTied_toUpright.restrict _) (uprightRefinement R hE) (arc_end R hE)

theorem isRestriction : (E.uprightRestriction R).part.IsRestriction
    (R.toDiffeomorph ∘ E.embedding.map) :=
  (E.uprightRestriction R).isRestriction (E.isOntoComponents_comp R)

/-- **The embedding of this part.** -/
def cutEmbedding : (cutting R hE).graph.Embedding B.graph :=
  (isRestriction (E := E) R).embedding (E.isOntoComponents_comp R)

/-- It is the embedding of the upright graphs. -/
theorem refines_cutEmbedding : CutGraph.Embedding.Refines E.embedding (cutEmbedding R hE)
    (cutting R hE).refines R.refines where
  map_comp _ := rfl
  arc_strand r := by
    refine (congrArg R.refines.arc ((E.uprightRestriction R).strand_part r)).trans ?_
    exact (hE.restriction.arc_refinement E.isOntoComponents R.refines (E.isOntoComponents_comp R)
      _).symm
  coupon_coupon c := congrArg Subtype.val ((E.uprightPart R).couponEquiv.apply_symm_apply _)
  notMem_range c hc h := by
    obtain ⟨c', h'⟩ := hE.restriction.exists_coupon_of_refinement R.refines
      (c := (E.uprightPart R).couponEquiv c) h
    exact hc ⟨c', (E.uprightPart R).couponEquiv.symm_apply_eq.2 (Subtype.ext h')⟩

/-- The maps off the graphs agree. -/
theorem map_cutEmbedding (q : P₀.space.W) (h : q ∈ (cutting R hE).graph.supportᶜ)
    (h' : (cutEmbedding R hE).map q ∈ B.graph.supportᶜ) :
    B.map ⟨_, h'⟩ = (cutting R hE).map ⟨q, h⟩ :=
  (refines_cutEmbedding R hE).map_eq E.agree (cutting R hE).agree R.agree surjective_id q h h'

theorem map_strandBase (r : (cutting R hE).graph.Strand) :
    (cutting R hE).map ((cutting R hE).graph.strandBase r) =
      B.map (B.graph.strandBase ((cutEmbedding R hE).strand r)) := by
  have h := (isRestriction (E := E) R).thick_eq r (p := (1 / 2, 1, 1)) (by norm_num [box])
  exact (map_cutEmbedding R hE _ ((cutting R hE).graph.strandBase r).2
    (mem_of_eq_of_mem h.symm (B.graph.strandBase _).2)).symm.trans
      (congrArg B.map (Subtype.ext h.symm))

theorem map_couponBase (c : Fin (cutting R hE).graph.coupons) :
    (cutting R hE).map ((cutting R hE).graph.couponBase c) =
      B.map (B.graph.couponBase ((cutEmbedding R hE).coupon c)) := by
  have h := (isRestriction (E := E) R).coupon_eq c (1 / 2, 1 / 2, 1) (by norm_num [box])
  exact (map_cutEmbedding R hE _ ((cutting R hE).graph.couponBase c).2
    (mem_of_eq_of_mem h.symm (B.graph.couponBase _).2)).symm.trans
      (congrArg B.map (Subtype.ext h.symm))

/-- The places of the starts of a strand and of its image on the arcs are the same. -/
theorem height_eq {r : (cutting R hE).graph.Strand} {s : B.graph.Strand}
    (hs : (cutEmbedding R hE).strand r = s) :
    (cutting R hE).refines.height r 1 = R.refines.height s 1 := by
  subst hs
  refine (R.refines.eq_height ?_).symm
  have h₀ : ((1 / 2 : ℝ), (1 : ℝ), (1 : ℝ)) ∈ box := by norm_num [box]
  refine ((isRestriction (E := E) R).thick_eq r h₀).trans ((congrArg (cutEmbedding R hE).map
    ((cutting R hE).refines.front_eq r 1)).trans (congrArg R.toDiffeomorph ?_))
  exact (E.map_arc _ _ ⟨by norm_num, Subtype.prop _, by norm_num⟩).trans
    (congrArg (fun r => P.graph.arc r _) ((refines_cutEmbedding R hE).arc_strand r).symm)

variable (H : M.IsPart L i) (H' : M'.IsPart L' i') (hi : Injective i) (hi' : Injective i')

include H H' hi hi' in
/-- A track that has the points of that of the image prescribes the chosen track of the marked
point. -/
theorem track_eq {r : (cutting R hE).graph.Strand} {a : Marks M M'} {b : Marks L L'}
    (ha : (cutting R hE).refines.arc r = P₀.arcAt a)
    (hb : (cutEmbedding R hE).strand r = B.strandAt b) (he : markEnd b = markEnd a)
    {t : Path x ((cutting R hE).map ((cutting R hE).graph.strandBase r))}
    (ht : ∀ s, t s = B.colouring.strandTrack (B.strandAt b) s) :
    Path.Homotopic.Quotient.trans (.mk t)
        ((cutting R hE).refines.arcClass (cutting R hE).agree ha) =
      (markTrack a).trans (P₀.tileClass a) := by
  have h₀ := UprightCobordism.arc_arcAt R.refines R.place_eq b
  have hr : E.embedding.arc (P₀.arcAt a) = P.arcAt b :=
    (congrArg E.embedding.arc ha.symm).trans (((refines_cutEmbedding R hE).arc_strand r).symm.trans
      ((congrArg R.refines.arc hb).trans h₀))
  obtain ⟨h₁, h₂⟩ := markTrack_heq H H' hi hi' (E.markTile_eq hr he)
  have hf : ∀ t, P₀.map (P₀.graph.front (P₀.arcAt a) t) = P.map (P.graph.front (P.arcAt b) t) :=
    fun t => (E.agree _ _ (hr ▸ (E.map_arc (P₀.arcAt a) (1 / 2, t, 1)
      ⟨by norm_num, t.2, by norm_num⟩).symm)).symm
  have key := (congrArg (Path.Homotopic.Quotient.trans · (R.refines.arcClass R.agree h₀))
    (B.markTrack_trans b)).symm.trans ((Path.Homotopic.Quotient.trans_assoc _ _ _).trans
      (congrArg _ (UprightCobordism.tileClass_trans R.refines R.place_eq R.agree b)))
  exact eq_of_heq ((trans_heq rfl (by simpa using ht 1) (hf 1) (mk_heq ht)
    (along_heq hf (height_eq R hE hb) rfl _ _ _ _)).trans ((heq_of_eq key).trans
      (trans_heq rfl h₁.symm (hf 1).symm h₂.symm
        (along_heq (fun t => (hf t).symm) (congrArg unitLevel he) rfl _ _ _ _))))

/-- **The part of a refinement with cut arcs**, with the tracks of the refinement. -/
def tracked : P₀.Cutting where
  toCutting := cutting R hE
  track r := (B.colouring.strandTrack ((cutEmbedding R hE).strand r)).cast rfl
    (map_strandBase R hE r)
  couponTrack c := (B.colouring.couponTrack ((cutEmbedding R hE).coupon c)).cast rfl
    (map_couponBase R hE c)
  track_eq r a ha hc he := by
    have hb := (B.strandAt_mark _ ((isRestriction (E := E) R).mem_cut_strand hc)).symm
    have he' := (B.graph.strand_eq_iff.1 (rfl : _ = (cutEmbedding R hE).strand r)).2
      ((isRestriction (E := E) R).mem_cut _ hc _)
    exact track_eq R hE H H' hi hi' ha hb ((B.mark_end _).trans (he'.symm.trans he.symm)) fun s =>
      congrArg (fun r => B.colouring.strandTrack r s) hb
  colour r := _
  iso r := Iso.refl _

end UprightBordism.Part

end FurtherTheorems.GraphHQFT

end
