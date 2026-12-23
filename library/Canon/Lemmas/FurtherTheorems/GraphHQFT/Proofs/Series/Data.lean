/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.Bordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Strand

/-!
# Inserted coupons are erased

A coloured graph with cut arcs between surfaces refines an upright graph.  An inserted coupon can be
erased such that the matrices stay, and the other strands keep their tracks and splittings along the
arcs of the upright graph.

## Main results

* `FurtherTheorems.GraphHQFT.CutBordism.exists_erased`: the graph without the coupon.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

/-- An isomorphism after the identity of an element that is the unit. -/
theorem TensorCat.GroupAction.isoId_compIso {G : Type w} [Group G] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] (T : GroupAction G C) {a b c : G} {Y Z : C} (ha : a = 1) (h : a * b = c)
    (hb : c = b) (κ : Y ≅ (T.F b).obj Z) :
    T.compIso h ((T.isoId ha).app Y).symm κ ≪≫ (T.congrIso hb).app Z = κ := by
  subst ha hb
  have e : ((T.isoId rfl).app Y).symm =
      Iso.refl Y ≪≫ (T.unitIso.app Y).symm ≪≫ (T.congrIso rfl).app Y := by
    ext
    simp [isoId, congrIso]
  rw [e, T.compIso_unit rfl rfl h]
  ext
  simp [congrIso]

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]

/-- There is a path that differs from a given one by a given element. -/
theorem exists_quot_eq (φ : FundamentalGroup.Concat X x ≃* G) {y : X} (p : Path x y) (a : G) :
    ∃ q : Path x y, quot φ (.mk q) (.mk p) = a := by
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath (φ.symm a).unop)
  refine ⟨l.trans p, ?_⟩
  have h : (Path.Homotopic.Quotient.mk (l.trans p)).trans (Path.Homotopic.Quotient.mk p).symm =
      .mk l := by
    refine (Path.Homotopic.Quotient.trans_assoc (.mk l) (.mk p) _).trans ?_
    simp
  rw [quot, h, hl]
  exact φ.apply_symm_apply a

section Tracks

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B} {φ : FundamentalGroup.Concat X x ≃* G} {W : HQFT.Cobordism.{0} 2}
  {Γ : CutGraph W} {g : C(↥Γ.supportᶜ, X)} (u : Γ.Colouring S φ g) {D : Fin Γ.coupons}

/-- There are tracks of the coupons such that two given coupons see a strand in the same way. -/
theorem CutGraph.Colouring.exists_couponElem {c : Fin Γ.coupons} (hc : c ≠ D) (a b : G) :
    ∃ T, u.couponElem T c * a = u.couponElem T D * b := by
  classical
  obtain ⟨q, hq⟩ := exists_quot_eq φ (u.couponTrack D) (a * b⁻¹)
  refine ⟨update u.couponTrack D q, ?_⟩
  rw [couponElem, couponElem, update_self, update_of_ne hc, quot_self, hq, one_mul,
    inv_mul_cancel_right]

namespace CutBordism

open UprightGraph.Refinement

variable {M N : LabelledSurface S φ} {B : CutBordism M N} {P : UprightBordism M N}
  (F : B.upright.Refinement P) (T : ∀ c, Path x (B.map (B.graph.couponBase c)))

theorem iso_withCouponTracks (s : B.graph.Strand)
    (h : ((B.recolourRefinement _ (B.colouring.couponTracksIso T) fun _ _ => .refl _).comp
      F).refines.arcElem ((B.recolourRefinement _ (B.colouring.couponTracksIso T) fun _ _ =>
        .refl _).comp F).agree φ rfl (B.upright.colouring.track s) (P.colouring.track _) =
      F.refines.arcElem F.agree φ rfl (B.upright.colouring.track s) (P.colouring.track _)) :
    ((B.recolourRefinement _ (B.colouring.couponTracksIso T) fun _ _ => .refl _).comp
      F).colouringIso.iso s ≪≫ (S.action.congrIso h).app _ = F.colouringIso.iso s :=
  S.action.isoId_compIso _ _ _ _

variable {D : Fin B.graph.coupons} {e : Bool} (h : B.graph.IsErasable D e)
  (hD : D ∉ range F.refines.coupon)

theorem track_erased (s : h.erase.Strand) {r : P.graph.Arc}
    (hr : F.refines.arc (h.oldStrand s) = r) :
    (B.upright.colouring.track (h.oldStrand s)).trans (F.refines.arcClass F.agree hr) =
      ((F.erased h hD).bordism.upright.colouring.track s).trans
        ((F.erased h hD).refinement.refines.arcClass (F.erased h hD).refinement.agree hr) := by
  symm
  change ((B.upright.colouring.track (h.oldStrand s)).trans (h.refinement.arcClass
    (F.agree_erase h hD) (h.arc_oldStrand s))).trans
      ((F.cutting.erase h hD).refines.arcClass (F.cutting.erase h hD).agree hr) = _
  exact (Path.Homotopic.Quotient.trans_assoc _ _ _).trans (congrArg _
    ((arcClass_trans (F.agree_erase h hD) (F.cutting.erase h hD).agree F.agree
      (h.arc_oldStrand s) hr).trans (arcClass_unique _ F.refines F.agree _ hr)))

end CutBordism

end Tracks

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {R : Reps k γ}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]

/-- Splittings of one colour, moved by one element. -/
theorem split_eq_of_congrIso (T : GroupAction G γ.GCentre) {I : Type*} {q d : I → G} {i j : I}
    (hij : i = j) {a a' : G} {A U : γ.GCentre} {σ : ColourSplit R a A} {σ' : ColourSplit R a' A}
    (ha : a = a') (hσ : σ ≍ σ') {e : d i = a} {e' : d j = a'} {θ : A ≅ (T.F (q i)).obj U}
    {θ' : A ≅ (T.F (q j)).obj U} (h : θ ≪≫ (T.congrIso (congrArg q hij)).app U = θ') :
    (⟨i, σ.ofIso e θ.symm⟩ : Σ i, ColourSplit R (d i) ((T.F (q i)).obj U)) =
      ⟨j, σ'.ofIso e' θ'.symm⟩ := by
  subst hij ha h
  obtain rfl := eq_of_heq hσ
  congr
  ext
  simp [GroupAction.congrIso]

variable {hγ : γ.IsGFusion k} [IsIdempotentComplete C]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : LabelledSurface (Crossing.structure' hγ.anchor cr) φ}

namespace CutBordism

open UprightGraph.Refinement

variable {B : CutBordism M N} {P : UprightBordism M N} (F : B.upright.Refinement P)

/-- **The data along the arcs do not see the tracks of the coupons.** -/
theorem arcData_withCouponTracks (T : ∀ c, Path x (B.map (B.graph.couponBase c))) (σ : B.Splits R)
    (s : {s : B.graph.Strand // s.1.1 ∉ B.graph.cut}) {r : P.graph.Arc}
    (hr : F.refines.arc s.1 = r) :
    arcData (B := B.withCouponTracks T) ((B.recolourRefinement _ _ _).comp F) σ s hr =
      arcData F σ s hr := by
  subst hr
  exact split_eq_of_congrIso (R := R) (Crossing.structure' hγ.anchor cr).action
    (q := fun ρ => quot φ ρ (P.colouring.track (F.refines.arc s.1)))
    (d := UprightGraph.degree φ) (σ := σ s) (σ' := σ s)
    (congrArg (Path.Homotopic.Quotient.trans _) (arcClass_refl_comp F.agree s.1)) rfl .rfl
      (iso_withCouponTracks F T s.1 _)

omit [IsAdditiveSpherical k C] in
theorem degree_erased {D : Fin B.graph.coupons} {e : Bool} (h : B.graph.IsErasable D e)
    (hD : D ∉ range F.refines.coupon) (s : h.erase.Strand) :
    B.colouring.degree (h.oldStrand s) = (F.erased h hD).bordism.colouring.degree s :=
  congrFun (ColouredCutGraph.degree_oldStrand (P := B.toColouredCutGraph)
    (F.colouring_erased h hD)) s

/-- **The data along the arcs when an inserted coupon is erased.** -/
theorem arcData_erased {D : Fin B.graph.coupons} {e : Bool} (h : B.graph.IsErasable D e)
    (hD : D ∉ range F.refines.coupon) {σ : B.Splits R} {σ' : (F.erased h hD).bordism.Splits R}
    (s : h.erase.Strand) (hs hs') (hσ : σ ⟨h.oldStrand s, hs⟩ ≍ σ' ⟨s, hs'⟩) {r : P.graph.Arc}
    (hr : F.refines.arc (h.oldStrand s) = r) : arcData F σ ⟨h.oldStrand s, hs⟩ hr =
      arcData (F.erased h hD).refinement σ' ⟨s, hs'⟩ hr := by
  subst hr
  exact split_eq_of_congrIso (R := R) (Crossing.structure' hγ.anchor cr).action
    (q := fun ρ => quot φ ρ (P.colouring.track (F.refines.arc (h.oldStrand s))))
    (d := UprightGraph.degree φ) (σ := σ ⟨_, hs⟩) (σ' := σ' ⟨s, hs'⟩)
    (track_erased F h hD s rfl) (degree_erased F h hD s) hσ rfl

omit [IsAdditiveSpherical k C] in
/-- There are tracks of the coupons such that the strand between an erased coupon and the coupon
next to it is seen from both in the same way. -/
theorem exists_couponTrack {D : Fin B.graph.coupons} {e : Bool} (h : B.graph.IsErasable D e) :
    ∃ T, cond e ((B.withCouponTracks T).colouring.inElem (B.graph.keep D h.slot.1).1 h.slot.2)
        ((B.withCouponTracks T).colouring.outElem (B.graph.keep D h.slot.1).1 h.slot.2) =
      cond e ((B.withCouponTracks T).colouring.outElem D ⟨0, B.graph.size_pos D⟩)
        ((B.withCouponTracks T).colouring.inElem D ⟨0, B.graph.size_pos D⟩) := by
  have hc := (B.graph.keep D h.slot.1).2
  cases e
  · exact B.colouring.exists_couponElem hc (B.colouring.outElem _ h.slot.2)
      (B.colouring.inElem D ⟨0, B.graph.size_pos D⟩)
  · exact B.colouring.exists_couponElem hc (B.colouring.inElem _ h.slot.2)
      (B.colouring.outElem D ⟨0, B.graph.size_pos D⟩)

/-- **An inserted coupon is erased** such that the matrices stay and the data along the arcs are
those of the strands other than the one that is not cut at the coupon. -/
theorem exists_erased [Nonempty R.Label] [PathConnectedSpace X]
    (hdim : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0) {f : Frame M R} {g : Frame N R}
    {D : Fin B.graph.coupons} {e : Bool} (h : B.graph.IsErasable D e)
    (hD : D ∉ range F.refines.coupon) (D₀ : B.Choice f g) :
    ∃ (B₁ : CutBordism M N) (F₁ : B₁.upright.Refinement P) (D₁ : B₁.Choice f g),
      B₁.matOf D₁ = B.matOf D₀ ∧ B₁.graph.coupons < B.graph.coupons ∧
        (range F.refines.coupon = {D}ᶜ → Surjective F₁.refines.coupon) ∧
          ∀ s, ∃ s', s'.1 ≠ B.graph.legStrand e (B.graph.first D) ∧
            ∃ hs, arcData F₁ D₁.split s rfl = arcData F D₀.split s' hs := by
  obtain ⟨T, he⟩ := exists_couponTrack h
  obtain ⟨D', hD'⟩ := (B.withCouponTracks T).exists_choice f g D₀.split
  let F' : (B.withCouponTracks T).upright.Refinement P := (B.recolourRefinement _ _ _).comp F
  obtain ⟨D₁, hD₁⟩ := (F'.erased h hD).bordism.exists_choice f g fun s =>
    (D₀.split ⟨h.oldStrand s.1, (h.oldStrand_mem_cut_iff _).not.2 s.2⟩).ofIso
      (degree_erased F' h hD s.1).symm (Iso.refl _)
  have key : ∀ {a a' : G} {A : γ.GCentre} (σ : ColourSplit R a A) (h : a' = a),
      σ ≍ σ.ofIso h (Iso.refl A) := by
    rintro a _ A σ rfl
    exact heq_of_eq (σ.ofIso_refl rfl).symm
  have hs r hr hr' : D'.split ⟨h.oldStrand r, hr⟩ ≍ D₁.split ⟨r, hr'⟩ :=
    (heq_of_eq (congrFun hD' _)).trans ((key _ _).trans (heq_of_eq (congrFun hD₁ _).symm))
  refine ⟨_, (F'.erased h hD).refinement, D₁, (F'.matOf_erased h hD hdim he hs).trans
    (B.matOf_withCouponTracks T hdim hD'), Nat.sub_lt D.pos one_pos, fun hr d => ?_, fun s =>
      ⟨⟨h.oldStrand s.1, (h.oldStrand_mem_cut_iff _).not.2 s.2⟩, h.oldStrand_ne _, rfl, ?_⟩⟩
  · obtain ⟨c, hc⟩ := hr.ge (B.graph.keep D d).2
    exact ⟨c, (B.graph.keep D).symm_apply_eq.2 (Subtype.ext hc)⟩
  · have h₀ : (h.oldStrand s.1).1.1 ∉ B.graph.cut := (h.oldStrand_mem_cut_iff _).not.2 s.2
    refine (arcData_erased F' h hD s.1 h₀ s.2 (hs _ _ _) rfl).symm.trans (Eq.trans ?_
      (arcData_withCouponTracks F T D₀.split ⟨_, h₀⟩ rfl))
    exact congrArg (fun σ => arcData F' σ ⟨_, h₀⟩ rfl) hD'

end CutBordism

end FurtherTheorems.GraphHQFT

end
