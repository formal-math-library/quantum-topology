/-
The algebra of handle slides and of cancelling pairs: strands which run through a new 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.Standing
import Canon.Lemmas.FurtherNotions.KirbyPlug.Plugs

/-!
# The boxes of handle slides and of cancelling pairs

Let two strands `J` and `K` of a picture of a framed link run through a box side by side.  A new
1-handle may be put round them together with a small circle: the morphism of the box stays the
identity.  Now it is a composite of two morphisms, and the first one, `c`, is a morphism at the
strand `K`, which turns one strand into two.  When `c` is led once round the component of `K` and
comes back to the box from above, two parallel strands run along this component, the small circle is
the one that came from `K`, and the new handle goes away with it.  What is left in the box is a
maximum and a minimum, which join `J` to the first of the two parallels: `J` has slid over the
component.

A strand that runs alone through a handle is a composite in the same way: it goes into one foot and
comes out of the other one.  In the other order these two morphisms are a small circle through the
handle.

## Main results

* `FurtherNotions.KirbyPlug.exists_slide`: the two composites of a handle slide.
* `FurtherNotions.KirbyPlug.foot_comp_maximum`: a strand that runs alone through a handle.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat

noncomputable section

namespace FurtherNotions.KirbyPlug

section Bend

variable {C : Type*} [Category C] [MonoidalCategory C] {A A' B B' D : C}

/-- A morphism from the unit whose first strands `A` turn down to `A'`. -/
def bendFirst (e : A' ⊗ A ⟶ 𝟙_ C) (x : 𝟙_ C ⟶ A ⊗ B) : A' ⟶ B :=
  (ρ_ A').inv ≫ A' ◁ x ≫ (α_ A' A B).inv ≫ e ▷ B ≫ (λ_ B).hom

/-- A morphism behind a bent morphism may be applied before the bending. -/
theorem bendFirst_comp (e : A' ⊗ A ⟶ 𝟙_ C) (x : 𝟙_ C ⟶ A ⊗ B) (k : B ⟶ B') :
    bendFirst e x ≫ k = bendFirst e (x ≫ A ◁ k) := by
  calc _ = (ρ_ A').inv ≫ A' ◁ x ≫ (α_ A' A B).inv ≫ (e ▷ B ≫ 𝟙_ C ◁ k) ≫ (λ_ B').hom := by
        rw [bendFirst]
        monoidal
    _ = _ := by
        rw [← whisker_exchange, bendFirst]
        monoidal

/-- Two bent morphisms one above the other are two morphisms from the unit joined by a maximum. -/
theorem comp_whiskerLeft_bendFirst (e : D ⊗ A ⟶ 𝟙_ C) (x : 𝟙_ C ⟶ A' ⊗ D) (y : 𝟙_ C ⟶ A ⊗ B) :
    x ≫ A' ◁ bendFirst e y = ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y)) ≫ (α_ A' D (A ⊗ B)).hom ≫
      A' ◁ ((α_ D A B).inv ≫ e ▷ B ≫ (λ_ B).hom) := by
  rw [bendFirst, tensorHom_def]
  monoidal

/-- Two morphisms from the unit may be put side by side one after the other. -/
theorem comp_whiskerLeft_unit (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ B) :
    x ≫ (ρ_ A).inv ≫ A ◁ y = (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y) := by
  rw [tensorHom_def]
  monoidal

end Bend

/-- The full twist of a bundle may be moved over its maxima. -/
theorem bundleTwist_turn (A : KirbyTangleCat) :
    bundleTwist true A ▷ A ≫ capAt A = A ◁ bundleTwist true A ≫ capAt A := by
  let := KirbyValue.rightRigidCategory
  have h := rightAdjointMate_comp_evaluation (X := A) (KirbyValue.twist.hom.app A)
  have e : ε_ A Aᘁ = capAt A := bundlePairing_evaluation A
  rw [KirbyValue.isRibbon_twist.2 A] at h
  rw [← e]
  exact h

/-- A crossing at the minima of a bundle and a full twist cancel. -/
theorem cupAt_comp_braiding (A : KirbyTangleCat) :
    cupAt A ≫ (β_ A A).hom ≫ bundleTwist true A ▷ A = cupAt A := by
  let := bundlePairing A
  have hr : Curl.curlRight A = bundleTwist true A := by
    rw [Curl.curlRight, bundlePairing_coevaluation, bundlePairing_evaluation]
    exact (bundleTwist_eq_curl true A).symm
  have h := Curl.coevaluation_braiding_curl (X := A) (Pivotal.eq_of_whiskerRight_comp_evaluation_eq
    (X := A) (X' := A) (by
      rw [Curl.curlLeft_whiskerRight_evaluation, ← Curl.whiskerLeft_curlRight_evaluation, hr,
        bundlePairing_evaluation, bundleTwist_turn]))
  rwa [hr, bundlePairing_coevaluation] at h

open KirbyHandles KirbyHandles.NormalForm

/-- The feet of a standing handle change places. -/
theorem standing_comp_braiding (A : KirbyTangleCat) :
    standing A ≫ (β_ A A).hom = standing A := by
  have h : ringAt A = bundleTwist true A ≫ ringAt A := by
    rw [← ringAt_naturality, ringAt_comp_bundleTwist]
  calc _ = cupAt A ≫ (β_ A A).hom ≫ ringAt A ▷ A := by
        rw [standing, Category.assoc, BraidedCategory.braiding_naturality_right]
    _ = cupAt A ≫ (β_ A A).hom ≫ bundleTwist true A ▷ A ≫ ringAt A ▷ A := by
        rw [← comp_whiskerRight, ← h]
    _ = _ := by
        rw [reassoc_of% (cupAt_comp_braiding A), standing_eq]

/-- A maximum and a minimum straighten to one strand. -/
theorem bendFirst_capOne_cupOne : bendFirst capOne cupOne = 𝟙 strand := by
  have h := cupAt_capAt strand
  rw [nestedCup_strand, nestedCap_strand] at h
  rw [bendFirst, reassoc_of% h, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

/-- The nested minima of two strands, the first of which turns down, are a minimum beside one
strand. -/
theorem bendFirst_cupAt :
    bendFirst capOne (cupAt (strand ⊗ strand) ≫ (α_ strand strand (strand ⊗ strand)).hom) =
      (λ_ strand).inv ≫ cupOne ▷ strand ≫ (α_ strand strand strand).hom := by
  have h := cupAt_tensor strand strand rfl
  rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.comp_id, nestedCup_strand] at h
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, ← bendFirst_comp,
    bendFirst_capOne_cupOne, Category.id_comp]

/-- A minimum between two strands, joined to the first one by a maximum, straightens. -/
theorem whiskerLeft_cupOne_capOne : strand ◁ ((λ_ strand).inv ≫ cupOne ▷ strand ≫
    (α_ strand strand strand).hom) ≫ (α_ strand strand (strand ⊗ strand)).inv ≫
      capOne ▷ (strand ⊗ strand) ≫ (λ_ (strand ⊗ strand)).hom = 𝟙 (strand ⊗ strand) := by
  calc _ = bendFirst capOne cupOne ▷ strand := by
        rw [bendFirst]
        monoidal
    _ = _ := by
        rw [bendFirst_capOne_cupOne, id_whiskerRight]

/-- The first two of three strands turn back: they are joined by a maximum and by a minimum. -/
def turnBack : strand ⊗ (strand ⊗ strand) ⟶ strand ⊗ (strand ⊗ strand) :=
  (α_ strand strand strand).inv ≫ (capOne ≫ cupOne) ▷ strand ≫ (α_ strand strand strand).hom

section Feet

attribute [local instance] KirbyValue.rightRigidCategory

open Enlargement

variable {N : ℕ} (j : Fin N) (b : Bool)

/-- One of the two feet of the handle `j`, with the strands `A`. -/
def foot (A : KirbyTangleCat) : Bool → (𝟙_ (KirbyFeet N) ⟶ (⟨A⟩ : KirbyFeet N))
  | false => firstFoot A j
  | true => secondFoot A j

/-- **The two feet of a handle side by side**, in any order, are a standing handle. -/
theorem foot_tensorHom_foot (A : KirbyTangleCat) :
    (λ_ (𝟙_ (KirbyFeet N))).inv ≫ (foot j A b ⊗ₘ foot j A (!b)) =
      used (Y := ⟨A ⊗ A⟩) {j} (standing A) := by
  have h : (λ_ (𝟙_ (KirbyFeet N))).inv ≫ (foot j A false ⊗ₘ foot j A true) =
      used (Y := ⟨A ⊗ A⟩) {j} (standing A) := by
    refine (firstFoot_tensorHom_secondFoot j A).trans (congrArg (used {j}) ?_)
    rw [standing_eq, ← bundlePairing_coevaluation A]
    rfl
  cases b with
  | false => exact h
  | true =>
    have e := congrArg (· ≫ (β_ (⟨A⟩ : KirbyFeet N) ⟨A⟩).hom) h
    simp only [Category.assoc] at e
    rw [BraidedCategory.braiding_naturality, braiding_hom] at e
    erw [used_comp_incl, standing_comp_braiding] at e
    rw [← e, ← braiding_hom, braiding_tensorUnit_left, unitors_equal, Category.assoc,
      Iso.hom_inv_id_assoc]
    rfl

/-- A maximum. -/
def maximum : (strands 1 ⊗ strands 1 : KirbyFeet N) ⟶ 𝟙_ (KirbyFeet N) :=
  incl capOne

/-- **A strand that runs alone through a handle** comes out of one foot and goes into the other one.
When the two feet follow each other in the other order, the strand is a small circle through the
handle, and both go away. -/
theorem foot_comp_maximum : foot j strand b ≫ (ρ_ (strands 1)).inv ≫
    (strands 1 : KirbyFeet N) ◁ foot j strand (!b) ≫ maximum =
      used (X := 𝟙_ (KirbyFeet N)) (Y := 𝟙_ (KirbyFeet N)) {j} (𝟙 (𝟙_ KirbyTangleCat)) := by
  have h : standing strand ≫ capOne = 𝟙 (𝟙_ KirbyTangleCat) := by
    rw [standing, nestedCup_strand]
    exact cointegralTangle_comp_cap
  have e := (comp_whiskerLeft_unit _ _).trans (foot_tensorHom_foot j b strand)
  refine Eq.trans ?_ ((congrArg (· ≫ maximum) e).trans ((used_comp_incl _ _ _).trans
    (congrArg (used {j}) h)))
  exact ((Category.assoc _ _ _).trans (congrArg (foot j strand b ≫ ·) (Category.assoc _ _ _))).symm

/-- A foot with three strands. -/
def footLeft : 𝟙_ (KirbyFeet N) ⟶ strands 1 ⊗ (strands 1 ⊗ strands 1) :=
  foot j (KirbyTangleCat.mk 3) b

/-- A foot with three strands. -/
def footRight : 𝟙_ (KirbyFeet N) ⟶ (strands 1 ⊗ strands 1) ⊗ strands 1 :=
  foot j (KirbyTangleCat.mk 3) b

/-- The foot with one strand on the left is the foot with one strand on the right, up to brackets.
-/
theorem footLeft_eq : footLeft j b = footRight j b ≫ (α_ _ _ _).hom :=
  (Category.comp_id _).symm

/-- When two feet are joined by one strand, this strand is a small circle through the handle, and
the other strands go on. -/
theorem footRight_comp_whiskerLeft : footRight j b ≫
    (strands 1 ⊗ strands 1 : KirbyFeet N) ◁ bendFirst maximum (footLeft j (!b)) =
      used (Y := (strands 1 ⊗ strands 1) ⊗ (strands 1 ⊗ strands 1)) {j}
        (cupAt (strand ⊗ strand)) := by
  rw [comp_whiskerLeft_bendFirst]
  refine (congrArg (· ≫ _) (foot_tensorHom_foot j b (KirbyTangleCat.mk 3))).trans ?_
  have h := standing_erase (strand ⊗ strand) rfl
  rw [eqToHom_refl, MonoidalCategory.whiskerLeft_id, Category.id_comp] at h
  rw [← h]
  refine Eq.trans ?_ (used_comp_incl (X := 𝟙_ (KirbyFeet N))
    (Y := ((strands 1 ⊗ strands 1) ⊗ strands 1) ⊗ (strands 1 ⊗ (strands 1 ⊗ strands 1)))
    (Z := (strands 1 ⊗ strands 1) ⊗ (strands 1 ⊗ strands 1)) {j} (standing (KirbyTangleCat.mk 3))
    _)
  refine congrArg (used {j} (standing (KirbyTangleCat.mk 3)) ≫ ·) ?_
  simp only [maximum, associator_hom, associator_inv]
  erw [incl_whiskerRight, incl_comp, incl_comp, whiskerLeft_incl, incl_comp]
  rfl

/-- A morphism made with some handles is bent as the morphism itself. -/
theorem bendFirst_incl_used {A' A B : KirbyTangleCat} (J : Set (Fin N))
    (e : A' ⊗ A ⟶ 𝟙_ KirbyTangleCat) (x : 𝟙_ KirbyTangleCat ⟶ A ⊗ B) :
    bendFirst (A' := (⟨A'⟩ : KirbyFeet N)) (A := ⟨A⟩) (B := ⟨B⟩) (incl e) (used J x) =
      used J (bendFirst e x) := by
  rw [bendFirst, associator_inv, incl_whiskerRight]
  erw [whiskerLeft_used, incl_comp, incl_comp, used_comp_incl, incl_comp_used]
  rfl

/-- The two feet of a handle, joined by a maximum, are a minimum beside one strand. -/
theorem bendFirst_comp_whiskerLeft : bendFirst maximum (footLeft j b) ≫
    (strands 1 : KirbyFeet N) ◁ bendFirst maximum (footLeft j (!b)) =
      used (X := strands 1) (Y := strands 1 ⊗ (strands 1 ⊗ strands 1)) {j}
        ((λ_ strand).inv ≫ cupOne ▷ strand ≫ (α_ strand strand strand).hom) := by
  rw [bendFirst_comp, footLeft_eq j b, Category.assoc, ← associator_naturality_right,
    ← Category.assoc, footRight_comp_whiskerLeft]
  refine Eq.trans ?_ ((bendFirst_incl_used {j} capOne _).trans
    (congrArg (used {j}) bendFirst_cupAt))
  exact congrArg (bendFirst maximum) (used_comp_incl _ _ _)

/-- **The two boxes of a handle slide.**  In a box with the strands `J` and `K` the identity, with a
new handle `j` put in, is a composite of a morphism `c` at the strand `K` and a morphism `g`.  When
`c` follows `g`, the handle `j` goes away as well, and `J` is joined to the first of the two
strands that `c` makes of `K`, by a maximum and a minimum. -/
theorem exists_slide : ∃ (c : (strands 1 : KirbyFeet N) ⟶ strands 1 ⊗ strands 1)
    (g : strands 1 ⊗ (strands 1 ⊗ strands 1) ⟶ strands 1 ⊗ strands 1),
      strands 1 ◁ c ≫ g = used (X := strands 1 ⊗ strands 1) (Y := strands 1 ⊗ strands 1) {j}
        (𝟙 (strand ⊗ strand)) ∧
      g ≫ strands 1 ◁ c = used (X := strands 1 ⊗ (strands 1 ⊗ strands 1))
        (Y := strands 1 ⊗ (strands 1 ⊗ strands 1)) {j} turnBack := by
  refine ⟨bendFirst maximum (footLeft j true), (α_ _ _ _).inv ≫ maximum ▷ strands 1 ≫
    (λ_ (strands 1)).hom ≫ bendFirst maximum (footLeft j false), ?_, ?_⟩
  · have h := congrArg (fun k => (strands 1 : KirbyFeet N) ◁ k ≫ (α_ _ _ _).inv ≫
      maximum ▷ (strands 1 ⊗ strands 1) ≫ (λ_ _).hom) (bendFirst_comp_whiskerLeft j true)
    refine Eq.trans ?_ (h.trans ?_)
    · calc _ = (strands 1 : KirbyFeet N) ◁ bendFirst maximum (footLeft j true) ≫ (α_ _ _ _).inv ≫
            (maximum ▷ strands 1 ≫ 𝟙_ (KirbyFeet N) ◁ bendFirst maximum (footLeft j false)) ≫
              (λ_ _).hom := by
            monoidal
        _ = _ := by
            rw [← whisker_exchange]
            simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, Bool.not_true,
              associator_inv_naturality_right_assoc]
    · simp only [maximum, associator_inv]
      erw [whiskerLeft_used, incl_whiskerRight, incl_comp, incl_comp, used_comp_incl]
      exact congrArg (used {j}) whiskerLeft_cupOne_capOne
  · simp only [Category.assoc]
    refine (congrArg (fun k => (α_ _ _ _).inv ≫ maximum ▷ strands 1 ≫ (λ_ _).hom ≫ k)
      (bendFirst_comp_whiskerLeft j false)).trans ?_
    simp only [maximum, associator_inv]
    erw [incl_whiskerRight, incl_comp_used, incl_comp_used, incl_comp_used]
    have h : (α_ strand strand strand).inv ≫ capOne ▷ strand ≫ (λ_ strand).hom ≫ (λ_ strand).inv ≫
        cupOne ▷ strand ≫ (α_ strand strand strand).hom = turnBack := by
      simp [turnBack]
    exact congrArg (used {j}) h

end Feet

end FurtherNotions.KirbyPlug

end
