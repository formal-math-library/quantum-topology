/-
The coupon at which a bundle takes the place of a strand.
-/
import Canon.Lemmas.Kirby.Handlebody.Twist
import Canon.Lemmas.FurtherNotions.KirbyComponent.Coupon
import Canon.Lemmas.FurtherNotions.KirbyHandles.RingedBundle
import Canon.Lemmas.FurtherNotions.KirbyValue.RibbonStructure

/-!
# The coupon of a slide in progress

A bundle `A` has slid over a part of a marked strand.  There the strand is drawn once, and beyond
that part the bundle takes its place.  Between them is a coupon: the strand and the bundle, which
comes from the right edge, pass together through one dotted unknot.  A bundle that fills a dotted
unknot is free from the other strands, so the coupon moves past crossings and dotted unknots, and
around the maxima and minima of its own strand.

## Main definitions

* `FurtherNotions.KirbyComponent.IsCarried`: coupons fed by a bundle that fills a dotted unknot.
* `FurtherNotions.KirbyComponent.joint`: the coupon on a strand that runs upwards or downwards.

## Main results

* `FurtherNotions.KirbyComponent.isMate_joint`, `isMate_joint'`: the coupon turns at a maximum.
-/

open CategoryTheory MonoidalCategory

namespace FurtherNotions.KirbyComponent

open Kirby Kirby.KirbyTangleCat

/-- A coupon through a dotted unknot which its last strand fills; apart from that it passes dotted
unknots. -/
def IsCarried {P Z R : KirbyTangleCat} (f : P ⊗ Z ⟶ R) : Prop :=
  ∃ g : P ⊗ Z ⟶ R, IsRingNatural g ∧ f = P ◁ ringAt Z ≫ g

section Carried

variable {P Z R : KirbyTangleCat} {f : P ⊗ Z ⟶ R}

/-- A strand that passes dotted unknots may stand between a dotted unknot and the coupon. -/
theorem passStrand_whiskerLeft_ringAt {Q : KirbyTangleCat} {h : Q ⊗ Z ⟶ Z ⊗ Q}
    (e : Q ◁ ringAt Z ≫ h = h ≫ ringAt Z ▷ Q) (g : P ⊗ Z ⟶ R) :
    passStrand h (P ◁ ringAt Z ≫ g) = (P ⊗ Q) ◁ ringAt Z ≫ passStrand h g :=
  calc _ = (α_ P Q Z).hom ≫ P ◁ (h ≫ ringAt Z ▷ Q) ≫ (α_ P Z Q).inv ≫ g ▷ Q := by
        simp only [passStrand]
        monoidal
    _ = _ := by
        rw [← e]
        simp only [passStrand]
        monoidal

/-- The last strand passes others in front or behind. -/
theorem IsCarried.passStrand_eq (hf : IsCarried f) (Q : KirbyTangleCat) :
    passStrand (β_ Q Z).hom f = passStrand (β_ Z Q).inv f := by
  obtain ⟨g, -, rfl⟩ := hf
  have h : ∀ h : Q ⊗ Z ⟶ Z ⊗ Q, Q ◁ ringAt Z ≫ h = h ≫ ringAt Z ▷ Q →
      passStrand h (P ◁ ringAt Z ≫ g) =
        (α_ P Q Z).hom ≫ P ◁ (Q ◁ ringAt Z ≫ h) ≫ (α_ P Z Q).inv ≫ g ▷ Q := by
    intro h e
    rw [e]
    simp only [passStrand]
    monoidal
  rw [h _ (by simp), h _ (by simp), KirbyHandles.ringAt_comp_braiding]

/-- A carried coupon passes a bundle `Q`, behind which it stands afterwards. -/
theorem IsCarried.passStrand_comp_braiding (hf : IsCarried f) (Q : KirbyTangleCat) :
    passStrand (β_ Q Z).hom f ≫ (β_ R Q).hom = (β_ P Q).hom ▷ Z ≫ onLast Q f := by
  rw [hf.passStrand_eq, KirbyComponent.passStrand_comp_braiding]

/-- A carried coupon stays one with one more bundle on its right. -/
theorem isCarried_passStrand (hf : IsCarried f) (Q : KirbyTangleCat) :
    IsCarried (passStrand (β_ Q Z).hom f) := by
  obtain ⟨g, hg, rfl⟩ := hf
  refine ⟨passStrand (β_ Q Z).hom g, ?_,
    passStrand_whiskerLeft_ringAt (by simp) g⟩
  exact (isRingNatural_associator _ _ _).comp (((isRingNatural_braiding Q Z).whiskerLeft P).comp
    ((isRingNatural_associator_inv _ _ _).comp (hg.whiskerRight Q)))

/-- A carried coupon stays one with one more bundle on its left. -/
theorem isCarried_onLast (hf : IsCarried f) (W : KirbyTangleCat) : IsCarried (onLast W f) := by
  obtain ⟨g, hg, rfl⟩ := hf
  refine ⟨onLast W g, (isRingNatural_associator _ _ _).comp (hg.whiskerLeft W), ?_⟩
  simp only [onLast]
  monoidal

/-- A dotted unknot around the target is one around the first strand. -/
theorem IsCarried.comp_ringAt (hf : IsCarried f) : f ≫ ringAt R = ringAt P ▷ Z ≫ f := by
  obtain ⟨g, hg, rfl⟩ := hf
  rw [Category.assoc, ← hg.ringAt_comm, ← Category.assoc, KirbyHandles.ringAt_comp_ringAt,
    tensorHom_def, Category.assoc]

/-- Curls of the first strand pass to the target. -/
theorem IsCarried.twist (hf : IsCarried f) :
    bundleTwist true P ▷ Z ≫ f = f ≫ bundleTwist true R := by
  obtain ⟨g, -, rfl⟩ := hf
  have h : ringAt Z ≫ bundleTwist true Z = bundleTwist true Z ≫ ringAt Z :=
    KirbyValue.homMk_comp_bundleTwist (KirbyDiagram.ring Z.ends)
  have h' : (β_ P Z).hom ≫ (β_ Z P).hom ≫ P ◁ ringAt Z = P ◁ ringAt Z := by
    rw [← BraidedCategory.braiding_naturality_left,
      ← BraidedCategory.braiding_naturality_right_assoc, KirbyHandles.ringAt_comp_monodromy]
  refine Eq.trans ?_ (KirbyValue.twist.hom.naturality (P ◁ ringAt Z ≫ g)).symm
  change _ = bundleTwist true (P ⊗ Z) ≫ P ◁ ringAt Z ≫ g
  rw [KirbyValue.bundleTwist_tensor_true, tensorHom_def]
  simp only [Category.assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ← h, KirbyHandles.ringAt_comp_bundleTwist,
    ← whisker_exchange_assoc, reassoc_of% h', whisker_exchange_assoc]

end Carried

section Joint

variable (A : KirbyTangleCat)

/-- What takes the place of a strand: the bundle `A` or a single strand. -/
def colour (c : Bool) : KirbyTangleCat :=
  ⟨cond c A.ends 1⟩

attribute [local instance] bundlePairing

/-- The coupon at which a strand, coming from behind, is replaced by the bundle `A` or conversely:
a bundle slides over the arc up to there. -/
noncomputable def joint : (b : Bool) → colour A b ⊗ (strand ⊗ A) ⟶ colour A (!b)
  | false => (α_ strand strand A).inv ≫ action A
  | true => mate (X := strand) (Y := A) ((α_ strand strand A).inv ≫ action A)

/-- A crossing and a full twist at the maximum of a bundle cancel. -/
theorem braiding_comp_bundleTwist_evaluation (B : KirbyTangleCat) :
    (β_ B B).hom ≫ B ◁ bundleTwist true B ≫ ε_ B B = ε_ B B := by
  have h : bundleTwist true B = Curl.curlRight B := by
    rw [bundleTwist_eq_curl, Curl.curlRight, bundlePairing_coevaluation, bundlePairing_evaluation]
  rw [h, Curl.whiskerLeft_curlRight_evaluation, Iso.hom_inv_id_assoc]

/-- The coupon at which a bundle slides over an arc is carried. -/
theorem isCarried_action : IsCarried ((α_ strand strand A).inv ≫ action A) := by
  have hl : IsRingNatural (λ_ A).hom := by
    rw [leftUnitor_eq, eqToIso.hom]
    exact isRingNatural_eqToHom _
  refine ⟨(α_ strand strand A).inv ≫ capOne ▷ A ≫ (λ_ A).hom,
    (isRingNatural_associator_inv _ _ _).comp ((isRingNatural_capOne.whiskerRight A).comp hl), ?_⟩
  simp only [action, LoopTurn.act, Iso.inv_hom_id_assoc]
  rfl

/-- The coupon at the other end of a maximum is carried too. -/
theorem isCarried_mate {X Y Z : KirbyTangleCat} {J : X ⊗ Z ⟶ Y} (hJ : IsCarried J) :
    IsCarried (mate J) := by
  obtain ⟨g, hg, rfl⟩ := hJ
  have hr : IsRingNatural (ρ_ (Y ⊗ Z)).inv := by
    rw [rightUnitor_eq, eqToIso.inv]
    exact isRingNatural_eqToHom _
  have hl : IsRingNatural (λ_ X).hom := by
    rw [leftUnitor_eq, eqToIso.hom]
    exact isRingNatural_eqToHom _
  have hη : IsRingNatural (η_ X X) := bundlePairing_coevaluation X ▸ isRingNatural_cupAt X
  have hε : IsRingNatural (ε_ Y Y) := bundlePairing_evaluation Y ▸ isRingNatural_capAt Y
  refine ⟨mate g, hr.comp ((hη.whiskerLeft _).comp
    ((isRingNatural_associator_inv _ _ _).comp ((((isRingNatural_associator _ _ _).comp
      (((isRingNatural_braiding X Z).inv.whiskerLeft Y).comp
        ((hg.whiskerLeft Y).comp hε))).whiskerRight X).comp hl))), ?_⟩
  exact mate_whiskerLeft_comp _ _

/-- The coupon turns at a maximum. -/
theorem isMate_joint : IsMate (X := strand) (Y := A) (joint A false) (joint A true) :=
  isMate_mate _

/-- The coupon turns at a maximum, where the strand runs the other way. -/
theorem isMate_joint' : IsMate (X := A) (Y := strand) (joint A true) (joint A false) :=
  (isMate_joint A).symm _ _ (braiding_comp_bundleTwist_evaluation _)
    (braiding_comp_bundleTwist_evaluation _) (isCarried_action A).twist
      ((isCarried_action A).passStrand_eq _)

/-- A coupon passes the maximum from its right end to its left end. -/
theorem IsMate.comp_capAt {X Y Z : KirbyTangleCat} {J : X ⊗ Z ⟶ Y} {J' : Y ⊗ Z ⟶ X}
    (h : IsMate J J') : onLast Y J ≫ capAt Y = passStrand (β_ X Z).hom J' ≫ capAt X := by
  rw [← bundlePairing_evaluation, ← bundlePairing_evaluation]
  exact h

/-- A coupon passes the minimum from its right end to its left end. -/
theorem IsMate.cupAt_comp {X Y Z : KirbyTangleCat} {J : X ⊗ Z ⟶ Y} {J' : Y ⊗ Z ⟶ X}
    (h : IsMate J J') : cupAt Y ▷ Z ≫ onLast Y J' = cupAt X ▷ Z ≫ passStrand (β_ X Z).hom J := by
  rw [← bundlePairing_coevaluation, ← bundlePairing_coevaluation]
  exact h.coevaluation

/-- The coupon of a slide in progress is carried. -/
theorem isCarried_joint (b : Bool) : IsCarried (joint A b) := by
  cases b
  · exact isCarried_action A
  · exact isCarried_mate (isCarried_action A)

end Joint

end FurtherNotions.KirbyComponent
