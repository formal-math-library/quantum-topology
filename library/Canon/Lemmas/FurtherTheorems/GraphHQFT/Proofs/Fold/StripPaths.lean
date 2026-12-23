/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.LegColours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.PageStrips

/-!
# Paths at the corners of the strips

The tracks of an upright graph give paths to the base point from the corners of its strips, which go
back along the ways of the corners of its pages and then along the paths of those.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.stripCorner_injective`
* `FurtherTheory.GraphHQFT.exists_paths_strips`
-/

open Set Topology CategoryTheory TensorCat RibbonGraphB
open FurtherTheorems.GraphHQFT (CutGraph ColouredCutGraph)
open FieldTheoryResults.SurgeryHQFT (box)
open FieldTheoryResults.CutExterior (endBox)
open FurtherProofs.HQFTComparison (boxMix boxMix_mem)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph.IsUpright

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)

/-- Different corners of strips are different points. -/
theorem stripCorner_injective : Function.Injective h.stripCorner := by
  have hm : ∀ b : Bool, ((1 / 2, 1 / 2, -outward b) : ℝ × ℝ × ℝ) ∈ box := fun b => by
    cases b <;> norm_num [outward, box]
  have cross : ∀ r b p, h.stripCorner (.inr (r, b)) ≠ h.stripCorner (.inl p) := fun r b p e => by
    rcases h.cutGraph.arc_coupon _ _ _ _ (hm b) _
      (FurtherProofs.HQFTComparison.poleBox_mem p.2) e with ⟨e, -⟩ | ⟨e, -⟩ <;> norm_num at e
  rintro (p | ⟨r, b⟩) (p' | ⟨r', b'⟩) e
  · exact h.cutGraph.corner_injective e
  · exact (cross _ _ _ e.symm).elim
  · exact (cross _ _ _ e).elim
  · obtain rfl : r = r' := (CutGraph.uncutStrand h.byInputs).symm.injective <|
      by_contra fun ha => (h.cutGraph.arc_disjoint _ _ r.1.2 r'.1.2 ha).ne_of_mem
        (mem_image_of_mem _ (hm b)) (mem_image_of_mem _ (hm b')) e
    have := congrArg (fun p => p.2.2) (h.cutGraph.injOn_arc _ _ (hm b) (hm b') e)
    cases b <;> cases b' <;> norm_num [outward] at this <;> rfl

/-- The part of a thickened arc in front of the arc is simply connected. -/
theorem isSimplyConnected_before (r : h.cutGraph.Strand) :
    IsSimplyConnected (h.cutGraph.thick r '' {p ∈ box | 0 < p.2.2}) := by
  have : CompactSpace box := isCompact_iff_compactSpace.1
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  have hc := ((h.cutGraph.continuousOn_arc r.1.1 r.1.2).domRestrict.isClosedEmbedding
    (h.cutGraph.injOn_arc r.1.1 r.1.2).injective).isEmbedding
  have hS : {p ∈ box | 0 < p.2.2} = Subtype.val '' {p : box | 0 < p.1.2.2} := by
    ext p
    exact ⟨fun h => ⟨⟨p, h.1⟩, h.2, rfl⟩, by rintro ⟨p, h, rfl⟩; exact ⟨p.2, h⟩⟩
  rw [hS, image_image]
  refine hc.isSimplyConnected_image.2 (IsEmbedding.subtypeVal.isSimplyConnected_image.1 ?_)
  rw [← hS]
  have hv : Convex ℝ {p ∈ box | 0 < p.2.2} := ((convex_Icc _ _).prod ((convex_Icc _ _).prod
    (convex_Icc _ _))).inter ((convex_Ioi (0 : ℝ)).linear_preimage
      ((LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))))
  have := hv.contractibleSpace ⟨(0, 0, 1), by norm_num [box]⟩
  exact SimplyConnectedSpace.ofContractible _

/-- The way of the left end of a slit, and then to the start of the arc, is homotopic to the curve
from the end. -/
theorem turnPath_trans_homotopic (r : h.cutGraph.Strand)
    (q : Path (⟨h.stripCorner (.inr (r, false)), h.turn_one (.inr (r, false)) ▸
      h.turn_notMem _ 1⟩ : ↥h.cutGraph.supportᶜ) (h.cutGraph.strandBase r))
    (hq : ∀ t, (q t).1 ∈ h.cutGraph.thick r '' {p ∈ box | 0 < p.2.2}) :
    ((h.turnPath (.inr (r, false))).trans q).Homotopic (h.cutGraph.leftCurve r) := by
  have hs := h.isSimplyConnected_before r
  have hs' : IsSimplyConnected ((↑) ⁻¹' (h.cutGraph.thick r '' {p ∈ box | 0 < p.2.2}) :
      Set ↥h.cutGraph.supportᶜ) := by
    rwa [← IsEmbedding.subtypeVal.isSimplyConnected_image, image_preimage_eq_of_subset]
    rw [Subtype.range_coe]
    rintro _ ⟨p, hp, rfl⟩
    exact h.cutGraph.arc_notMem _ _ hp.1 hp.2.ne'
  refine .of_forall_mem_of_isSimplyConnected hs' _ _ (fun s => ?_) fun s => ?_
  · rw [Path.trans_apply]
    split_ifs
    · exact mem_image_of_mem _ ⟨(quarter_mem false _).1.1, lt_min zero_lt_one
        (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg zero_le_two (unitInterval.nonneg _)))⟩
    · exact hq _
  · refine mem_image_of_mem _ ⟨boxMix_mem (h.cutGraph.endPlace_mem r false)
      (by norm_num [box]) s, ?_⟩
    have : 0 < (1 - s : ℝ) * (200 / 9999) + s := by linarith [s.2.1]
    simpa [boxMix, CutGraph.endPlace, endBox] using this

end RibbonGraph.IsUpright

/-- A path that goes back to the start of another way from a point, along this way and back along a
third path. -/
theorem mk_eq_symm_of_homotopic {X : Type*} [TopologicalSpace X] {x a b b' c : X} {L : Path a c}
    {U : Path a b} {S : Path b' c} {A : Path x c} {τ : Path.Homotopic.Quotient x b'} (e : b = b')
    (hA : .mk A = τ.trans (.mk S)) (h : (U.trans (S.cast e rfl)).Homotopic L) {p : Path b' x}
    (hp : (U.symm.trans (L.trans A.symm)).Homotopic (p.cast e rfl)) :
    Path.Homotopic.Quotient.mk p = τ.symm := by
  subst e
  obtain ⟨τ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective τ
  have h₁ := Path.Homotopic.Quotient.eq.2 h
  have h₂ := Path.Homotopic.Quotient.eq.2 hp
  have h₃ : (Path.Homotopic.Quotient.mk A).symm = .mk (S.symm.trans τ.symm) :=
    (congrArg _ hA).trans (congrArg _ (Path.trans_symm τ S))
  simp only [Path.cast_rfl_rfl, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm] at h₁ h₂ h₃
  rw [← h₂, ← h₁, h₃, Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (.mk S), Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X}
  {φ : FundamentalGroup.Concat X x ≃* G}
  (P : ColouredXGraph S φ) (g : P.mapClass.Rep) {t : P.TrackSystem} (hP : P.IsFilling)
  {A : ∀ r, Path x (g.1.1 (P.graph.copyPoint (.inl r) (RibbonGraph.endPlace true)))}
  (hA : ∀ r, .mk (A r) = (GGraph.image g (t (.inl r)).2).trans
    (.mk (MappedGraph.startPath (P := (P.withMap g).toMappedGraph) r)))
  {T : ∀ c, Path x (g.1.1 (P.graph.copy (.inr c)))}
  (hT : ∀ c, .mk (T c) = GGraph.image g (t (.inr c)).2)

/-- **Paths to the base point at the corners of the strips**, along the tracks of the strata. -/
theorem exists_paths_strips : ∃ η : ∀ q, Path (g.1.1 q) x,
    (∀ e, Path.Homotopic.Quotient.mk (η (P.graph.copy e)) = (GGraph.image g (t e).2).symm) ∧
    ∀ v (hv : hP.2.stripCorner v ∈ P.graph.supportᶜ)
      (hg : ∀ w hw hw', (ColouredCutGraph.ofFilling (ColouredMappedGraph.trackFilling
        (P := P.withMap g) hP hA hT)).map ⟨w, hw⟩ = g.1.1 ⟨w, hw'⟩),
      ((trackColouring P g hP hA hT).cornerPath v).Homotopic
        (((hP.2.turnPath v).map (ColouredCutGraph.ofFilling (ColouredMappedGraph.trackFilling
          (P := P.withMap g) hP hA hT)).map.continuous).trans
            ((η ⟨hP.2.stripCorner v, hv⟩).cast (hg _ _ _) rfl)) := by
  let g' := (ColouredCutGraph.ofFilling (ColouredMappedGraph.trackFilling
    (P := P.withMap g) hP hA hT)).map
  let u := trackColouring P g hP hA hT
  have hη : ∀ q : ↥P.graph.supportᶜ, ∃ p : Path (g.1.1 q) x, ∀ v (e : hP.2.stripCorner v = q),
      (((hP.2.turnPath v).map g'.continuous).symm.trans (u.cornerPath v)).Homotopic
        (p.cast (congrArg g.1.1 (Subtype.ext e)) rfl) := by
    rintro ⟨q, hq⟩
    by_cases hv : ∃ v, hP.2.stripCorner v = q
    · obtain ⟨v, rfl⟩ := hv
      refine ⟨((hP.2.turnPath v).map g'.continuous).symm.trans (u.cornerPath v), fun v' e => ?_⟩
      obtain rfl := hP.2.stripCorner_injective e
      exact .refl _
    · exact ⟨(PathConnectedSpace.joined _ _).somePath, fun v e => (hv ⟨v, e⟩).elim⟩
  choose η hη using hη
  refine ⟨η, ?_, fun v hv hg => ?_⟩
  · rintro (r | c)
    · obtain ⟨a, rfl⟩ := (hP.2.legEquiv false).surjective r
      let s : hP.2.cutGraph.Strand := CutGraph.uncutStrand hP.2.byInputs a
      have e : hP.2.stripCorner (.inr (s, false)) = P.graph.copy (.inl (hP.2.legEquiv false a)) :=
        congrArg (P.graph.arc (hP.2.legEquiv false a)) (by norm_num [outward, RibbonGraph.centre])
      refine mk_eq_symm_of_homotopic (congrArg g.1.1 (Subtype.ext e)) (hA _) ?_ (hη _ _ e)
      have hs : P.graph.supportᶜ = hP.2.cutGraph.supportᶜ :=
        congrArg _ ((CutGraph.support_ofUncut _).trans hP.2.support_byInputs).symm
      let q : Path (⟨hP.2.stripCorner (.inr (s, false)), hP.2.turn_one (.inr (s, false)) ▸
          hP.2.turn_notMem _ 1⟩ : ↥hP.2.cutGraph.supportᶜ) (hP.2.cutGraph.strandBase s) :=
        ((P.graph.copyPath (.inl (hP.2.legEquiv false a)) RibbonGraph.centre
          (RibbonGraph.endPlace true)).map (Homeomorph.setCongr hs).continuous).cast
            (Subtype.ext e) (Subtype.ext rfl)
      have H := hP.2.turnPath_trans_homotopic s q fun t =>
        have h := (RibbonGraph.squarePath RibbonGraph.centre (RibbonGraph.endPlace true) t).2
        mem_image_of_mem _ ⟨⟨h.1, h.2, by norm_num⟩, zero_lt_one⟩
      exact (Path.map_trans _ q g'.continuous) ▸ H.map g'
    · refine mk_eq_symm_of_homotopic (S := .refl _) rfl
        ((hT c).trans (Path.Homotopic.Quotient.trans_refl _).symm) ?_ (hη _ (.inl (c, false)) rfl)
      exact ⟨.transRefl _⟩
  · refine Path.Homotopic.Quotient.eq.1 ?_
    have h := Path.Homotopic.Quotient.eq.2 (hη ⟨_, hv⟩ v rfl)
    rw [Path.Homotopic.Quotient.mk_trans]
    refine Eq.trans ?_ (congrArg _ h)
    rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans]

end FurtherTheory.GraphHQFT

end
