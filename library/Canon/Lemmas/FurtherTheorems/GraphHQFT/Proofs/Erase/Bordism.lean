/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Erase.Cutting

/-!
# Coloured graphs between surfaces without an inserted coupon

A coloured graph with cut arcs between surfaces refines an upright graph.  When an inserted coupon
is erased, the strands keep their tracks, colours and marked points.

## Main definitions

* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.erased`: the graph without the coupon.

## Main results

* `FurtherTheorems.GraphHQFT.UprightBordism.Refinement.mark_erased`, `isoAt_erased`: the marked points
  and the isomorphisms of their colours.
-/

open Set CategoryTheory TensorCat

universe w w' v' v u

noncomputable section

/-- An isomorphism over the unit, put together with another one. -/
theorem TensorCat.GroupAction.compIso_unit {G : Type w} [Group G] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] (T : GroupAction G C) {a b c : G} {X Y Z : C} (ha : 1 = a) (hb : b = c)
    (h : a * b = c) (f : X ≅ Y) (κ : Y ≅ (T.F b).obj Z) :
    T.compIso h (f ≪≫ (T.unitIso.app Y).symm ≪≫ (T.congrIso ha).app Y) κ =
      f ≪≫ κ ≪≫ (T.congrIso hb).app Z := by
  subst ha hb
  have h' : T.unitIso.inv.app Y ≫ (T.F 1).map κ.hom ≫ (T.mulIso h).hom.app Z = κ.hom :=
    congrArg Iso.hom (T.unitIso_compIso h κ)
  ext
  simp [GroupAction.compIso, FurtherTheory.GraphHQFT.transIso, GroupAction.congrIso, h']

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- A path in the class of the images of the paths between two points of a simply connected
space. -/
def alongPath {K : Type*} [TopologicalSpace K] [SimplyConnectedSpace K] (κ : C(K, X)) {s t : K}
    {y z : X} (hy : κ s = y) (hz : κ t = z) : Path y z :=
  ((PathConnectedSpace.somePath s t).map κ.continuous).cast hy.symm hz.symm

namespace CutGraph.IsErasable

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} {D : Fin Γ.coupons} {e : Bool}
  (h : Γ.IsErasable D e) {g : C(↥Γ.supportᶜ, X)} {g₁ : C(↥h.erase.supportᶜ, X)}
  (hg : UprightGraph.Refinement.Agree id (Γ.uprightMap g) (h.erase.uprightMap g₁))
  (u : Γ.Colouring S φ g)

/-- A path in the class `track`. -/
def trackPath (r : h.erase.Strand) : Path x (g₁ (h.erase.strandBase r)) :=
  (u.strandTrack (h.oldStrand r)).trans (alongPath ((h.erase.uprightMap g₁).comp
    (h.erase.toUpright.front r)) (s := h.refinement.height (h.oldStrand r) 1) (t := 1)
      (h.refinement.map_front_eq hg (h.arc_oldStrand r) 1) rfl)

/-- A path in the class `couponTrack`. -/
def couponPath (c : Fin h.erase.coupons) : Path x (g₁ (h.erase.couponBase c)) :=
  (u.couponTrack (Γ.keep D c)).trans (alongPath ((h.erase.uprightMap g₁).comp
    (h.erase.toUpright.couponFront c)) (s := (unitHalf, unitHalf)) (t := (unitHalf, unitHalf))
      (h.refinement.map_couponFront_eq hg c _) rfl)

end CutGraph.IsErasable

namespace UprightBordism.Refinement

variable {M N : LabelledSurface S φ} {B : CutBordism M N} {P : UprightBordism M N}
  (F : B.upright.Refinement P)

section Marks

variable {r : B.graph.Strand} {i : Marks M N}

/-- The arc of a marked point. -/
theorem arc_eq_of_mark {hr : r.1.1 ∈ B.graph.cut} (hi : B.mark (⟨r.1.1, hr⟩, r.1.2) = i) :
    F.refines.arc r = P.arcAt i := by
  subst hi
  exact (congrArg F.refines.arc (B.strandAt_mark r hr)).symm.trans
    (UprightCobordism.arc_arcAt (P' := B.uprightCobordism) F.refines F.place_eq _)

variable (hr : r.1.1 ∈ B.graph.cut) (h : F.refines.arc r = P.arcAt i) (hi : markEnd i = r.1.2)

include h hi

theorem mark_eq_of_arc : B.mark (⟨r.1.1, hr⟩, r.1.2) = i :=
  P.mark_eq ((F.arc_eq_of_mark rfl).symm.trans h) ((B.mark_end _).trans hi.symm)

include hr

/-- The track of a cut strand is that of its marked point. -/
theorem track_trans_arcClass : (B.upright.colouring.track r).trans (F.refines.arcClass F.agree h) =
    (markTrack i).trans (P.tileClass i) := by
  obtain rfl : B.strandAt i = r := F.mark_eq_of_arc hr h hi ▸ B.strandAt_mark r hr
  exact (congrArg (Path.Homotopic.Quotient.trans · _) (B.markTrack_trans i).symm).trans
    ((Path.Homotopic.Quotient.trans_assoc _ _ _).trans (congrArg _
      (UprightCobordism.tileClass_trans F.refines F.place_eq F.agree i)))

theorem arcElem_eq_between :
    F.refines.arcElem F.agree φ h (B.upright.colouring.track r) (P.colouring.track _) =
      between φ (markTrack i) (P.tileClass i) (P.colouring.track _) :=
  congrArg (FurtherTheory.GraphHQFT.quot φ · _) (F.track_trans_arcClass hr h hi)

omit hr hi in
/-- The isomorphism of the colours of a cut strand and its marked point is determined. -/
theorem isoAt_eq {hr : r.1.1 ∈ B.graph.cut} (hi : B.mark (⟨r.1.1, hr⟩, r.1.2) = i)
    (hb : F.refines.arcElem F.agree φ h (B.upright.colouring.track r) (P.colouring.track _) =
      between φ (markTrack i) (P.tileClass i) (P.colouring.track _)) :
    B.isoAt r hi = F.refines.arcIso F.agree F.colouringIso.iso h ≪≫
      (S.action.congrIso hb).app _ ≪≫ (P.colourIso i).symm := by
  obtain rfl : B.strandAt i = r := hi ▸ B.strandAt_mark r hr
  have key := (congrArg (S.action.compIso _ · _) (Iso.trans_assoc _ _ _)).trans
    (F.compIso_colourIso i)
  have aux : ∀ {Y Y' Z Z' : C} {a : Y ≅ Y'} {s : Y ≅ Z} {t : Z ≅ Z'} {p : Y' ≅ Z'},
      a.symm ≪≫ s ≪≫ t = p → a = s ≪≫ t ≪≫ p.symm := by
    rintro _ _ _ _ a s t _ rfl
    ext
    simp
  exact aux ((S.action.compIso_unit (B.between_tileClass i).symm hb _
    (B.isoAt _ hi).symm _).symm.trans key)

end Marks

variable {D : Fin B.graph.coupons} {e : Bool} (h : B.graph.IsErasable D e)
  (hD : D ∉ range F.refines.coupon)

/-- The maps off the graphs agree. -/
theorem agree_erase : UprightGraph.Refinement.Agree id (B.graph.uprightMap B.map)
    (h.erase.uprightMap (F.cutting.erase h hD).map) := fun w' w hw =>
  F.agree w' ⟨F.toDiffeomorph.symm w.1, _⟩ (hw.trans (F.toDiffeomorph.apply_symm_apply w.1).symm)

/-- **The coloured graph without an inserted coupon.** -/
def erased : P.Cutting where
  toCutting := F.cutting.erase h hD
  track := h.trackPath (F.agree_erase h hD) B.colouring
  couponTrack := h.couponPath (F.agree_erase h hD) B.colouring
  track_eq r i hr hc hi := by
    refine Eq.trans ?_ (F.track_trans_arcClass (r := h.oldStrand r)
      ((h.oldStrand_mem_cut_iff r).2 hc) hr (hi.trans (h.oldStrand_snd r).symm))
    change ((B.upright.colouring.track (h.oldStrand r)).trans (h.refinement.arcClass
      (F.agree_erase h hD) (h.arc_oldStrand r))).trans _ = _
    refine (Path.Homotopic.Quotient.trans_assoc _ _ _).trans (congrArg _ ?_)
    refine (UprightGraph.Refinement.arcClass_trans (F.agree_erase h hD)
      (F.cutting.erase h hD).agree F.agree (h.arc_oldStrand r) hr).trans ?_
    exact UprightGraph.Refinement.arcClass_unique _ F.refines F.agree _ hr
  colour r := B.colouring.colour (h.oldStrand r)
  iso := h.strandIso (F.agree_erase h hD) F.refines hD (F.cutting.erase h hD).agree F.colouringIso

theorem colouring_erased : (F.erased h hD).bordism.colouring.toUpright =
    h.colouring (F.agree_erase h hD) F.refines hD (F.cutting.erase h hD).agree F.colouringIso :=
  CutGraph.Colouring.toUpright_ofTracks _ _ _ _

variable {r : h.erase.Strand} {i : Marks M N} {hr' : (h.oldStrand r).1.1 ∈ B.graph.cut}
  (hi : B.mark (⟨(h.oldStrand r).1.1, hr'⟩, (h.oldStrand r).1.2) = i)

include hi in
/-- **The marked points of the strands are kept.** -/
theorem mark_erased (hr : r.1.1 ∈ h.erase.cut) :
    (F.erased h hD).bordism.mark (⟨r.1.1, hr⟩, r.1.2) = i :=
  (F.erased h hD).refinement.mark_eq_of_arc hr (F.arc_eq_of_mark hi)
    ((congrArg markEnd hi).symm.trans ((B.mark_end _).trans (h.oldStrand_snd r)))

/-- **The isomorphisms of the colours of the marked points are kept.** -/
theorem isoAt_erased {hr : r.1.1 ∈ h.erase.cut}
    (hi' : (F.erased h hD).bordism.mark (⟨r.1.1, hr⟩, r.1.2) = i) :
    (F.erased h hD).bordism.isoAt r hi' = B.isoAt (h.oldStrand r) hi := by
  have hr₀ := F.arc_eq_of_mark hi
  have he : markEnd i = (h.oldStrand r).1.2 := (congrArg markEnd hi).symm.trans (B.mark_end _)
  refine ((F.erased h hD).refinement.isoAt_eq hr₀ hi' ((F.erased h hD).refinement.arcElem_eq_between
    hr hr₀ (he.trans (h.oldStrand_snd r)))).trans (Eq.trans ?_
      (F.isoAt_eq hr₀ hi (F.arcElem_eq_between hr' hr₀ he)).symm)
  have aux : ∀ {a b c : G} (hab : a = b) (hbc : b = c) (hac : a = c) {Y Z Z' : C}
      (f : Y ≅ (S.action.F a).obj Z) (g : (S.action.F c).obj Z ≅ Z'),
      (f ≪≫ (S.action.congrIso hab).app Z) ≪≫ (S.action.congrIso hbc).app Z ≪≫ g =
        f ≪≫ (S.action.congrIso hac).app Z ≪≫ g := by
    rintro a _ _ rfl rfl _ Y Z Z' f g
    ext
    simp [GroupAction.congrIso]
  have key : ∀ {r₀ : P.graph.Arc} (hr₀ : F.refines.arc (h.oldStrand r) = r₀) {c : G}
      (hb : F.refines.arcElem F.agree φ hr₀ (B.upright.colouring.track _)
        (P.colouring.track r₀) = c)
      (hc : (F.cutting.erase h hD).refines.arcElem (F.cutting.erase h hD).agree φ hr₀
        (h.track (F.agree_erase h hD) B.upright.colouring.track r) (P.colouring.track r₀) = c)
      {Z : C} (f : (S.action.F c).obj (P.colouring.colour r₀) ≅ Z),
      (F.cutting.erase h hD).refines.arcIso (F.cutting.erase h hD).agree
        (F.erased h hD).iso hr₀ ≪≫ (S.action.congrIso hc).app _ ≪≫ f =
      F.refines.arcIso F.agree F.colouringIso.iso hr₀ ≪≫ (S.action.congrIso hb).app _ ≪≫ f := by
    rintro _ rfl c hb hc Z f
    exact aux _ _ _ _ _
  exact key hr₀ _ _ _

end UprightBordism.Refinement

end FurtherTheorems.GraphHQFT

end
