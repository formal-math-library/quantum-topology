/-
Actions on dual objects.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.FrobeniusPairing
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.Basic

/-!
# Actions on dual objects

A puncture of the lower row can be moved to the upper one, where it has the dual object.  The walls
around it act on this object in the reverse order and with the other signs.

## Main definitions

* `FurtherNotions.RTDefect.dualAct`: the action on the dual object.

## Main results

* `FurtherNotions.RTDefect.coevaluation_dualAct`, `FurtherNotions.RTDefect.coevaluation_dualAct_turn`: it is
  the action on the other end of the coevaluation, in front of the dual object or behind it.
* `FurtherNotions.RTDefect.dualAct_mul`, `FurtherNotions.RTDefect.dualAct_regularAct`: a symmetric Frobenius
  algebra is dual to itself.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat DefectTQFT.RTDefect
  FurtherTheory.RTDefect

noncomputable section

universe v u

namespace FurtherNotions.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {X X' Y Y' Z Z' : B}

/-- The action on an object `Y` that is dual to `X`: the strand passes in front of `Y` and is joined
to the other end of a coevaluation, after a turn back if the sign `s` of the action on `X` is
positive. -/
def dualAct (θ : 𝟭 B ≅ 𝟭 B) (s : ℤˣ) [ExactPairing Y X] (a : Z ⊗ X ⟶ X) : Z ⊗ Y ⟶ Y :=
  (tensorRightHomEquiv Z Y X Y).symm
    ((if s = 1 then θ.inv.app Z else 𝟙 Z : Z ⟶ Z) ≫ (ρ_ Z).inv ≫ Z ◁ η_ Y X ≫ passOne false Y a)

variable {θ : 𝟭 B ≅ 𝟭 B} {s : ℤˣ}

theorem dualAct_zero [Preadditive B] [MonoidalPreadditive B] [ExactPairing Y X] :
    dualAct (Y := Y) θ s (0 : Z ⊗ X ⟶ X) = 0 := by
  simp [dualAct, tensorRightHomEquiv]

omit [BraidedCategory B] in
/-- A morphism from a product with the dual object is determined by its value at the
coevaluation. -/
theorem eq_of_coevaluation [ExactPairing Y X] {f g : Z ⊗ Y ⟶ Y'}
    (h : Z ◁ η_ Y X ≫ (α_ Z Y X).inv ≫ f ▷ X = Z ◁ η_ Y X ≫ (α_ Z Y X).inv ≫ g ▷ X) : f = g :=
  (tensorRightHomEquiv Z Y X Y').injective (congrArg ((ρ_ Z).inv ≫ ·) h)

/-- A strand joined to the first end of the coevaluation, in front. -/
theorem coevaluation_dualAct [ExactPairing Y X] (a : Z ⊗ X ⟶ X) :
    Z ◁ η_ Y X ≫ actFirst X (dualAct θ s a) =
      (if s = 1 then θ.inv.app Z else 𝟙 Z : Z ⟶ Z) ▷ 𝟙_ B ≫ Z ◁ η_ Y X ≫ passOne false Y a :=
  (cancel_epi (ρ_ Z).inv).1 (((tensorRightHomEquiv Z Y X Y).apply_symm_apply _).trans
    (rightUnitor_inv_naturality_assoc _ _))

/-- What comes from the unit is not changed by a full turn. -/
theorem comp_turnIso_inv (hθ : IsTwist θ) (f : 𝟙_ B ⟶ Y) : f ≫ (turnIso θ Y).inv = f :=
  (Iso.comp_inv_eq _).2 ((θ.hom.naturality f).trans (by
    rw [hθ.app_unit]; exact Category.id_comp _)).symm

/-- A strand joined to the first end of the coevaluation, behind. -/
theorem coevaluation_dualAct_turn (hθ : IsTwist θ) [ExactPairing Y X] (a : Z ⊗ X ⟶ X) :
    Z ◁ η_ Y X ≫ actFirst X (dualAct θ s (conjAct (turnIso θ X) a)) =
      (if s = -1 then θ.hom.app Z else 𝟙 Z : Z ⟶ Z) ▷ 𝟙_ B ≫ Z ◁ η_ Y X ≫ passOne true Y a := by
  have h : θ.hom.app (Z ⊗ 𝟙_ B) = θ.hom.app Z ▷ 𝟙_ B :=
    (cancel_mono (ρ_ Z).hom).1 ((θ.hom.naturality (ρ_ Z).hom).symm.trans
      (rightUnitor_naturality (θ.hom.app Z)).symm)
  have h' : (Z ◁ η_ Y X ≫ passOne true Y a) ≫ (turnIso θ (Y ⊗ X)).hom =
      θ.hom.app Z ▷ 𝟙_ B ≫ Z ◁ η_ Y X ≫ passOne true Y a :=
    (θ.hom.naturality (Z ◁ η_ Y X ≫ passOne true Y a)).trans (by rw [h]; rfl)
  rw [coevaluation_dualAct, ← conjAct_turnIso_passOne hθ, conjAct, ← whiskerLeft_comp_assoc,
    comp_turnIso_inv hθ, ← Category.assoc (Z ◁ _), h', ← comp_whiskerRight_assoc]
  obtain rfl | rfl := Int.units_eq_one_or s
  · simp
  · simp

/-- Two strands joined to the coevaluation: the second one is joined to the dual object before the
first. -/
theorem coevaluation_dualAct_dualAct [ExactPairing Y X] {s' : ℤˣ} (a : Z ⊗ X ⟶ X)
    (c : Z' ⊗ X ⟶ X) (t : Z ⟶ Z) (t' : Z' ⟶ Z') (ht : t = if s = 1 then θ.inv.app Z else 𝟙 Z)
    (ht' : t' = if s' = 1 then θ.inv.app Z' else 𝟙 Z') :
    Z' ◁ (Z ◁ η_ Y X ≫ actFirst X (dualAct θ s a)) ≫ actFirst X (dualAct θ s' c) =
      𝟙 _ ⊗≫ (Z' ◁ t ≫ (β_ Z Z').inv ≫ Z ◁ t') ▷ 𝟙_ B ⊗≫
        (Z ◁ (Z' ◁ η_ Y X ≫ passOne false Y c) ≫ passOne false Y a) := by
  have h := braidCommute_whiskerRight_passOne (dualAct (Y := Y) θ s' c) a
  rw [BraidCommute] at h
  have h' : Z' ◁ passOne false Y a ≫ actFirst X (dualAct θ s' c) = 𝟙 _ ⊗≫ (β_ Z Z').inv ▷ (Y ⊗ X) ⊗≫
      (Z ◁ actFirst X (dualAct θ s' c) ≫ passOne false Y a) := by
    rw [h]
    calc _ = 𝟙 _ ⊗≫ ((β_ Z Z').inv ≫ (β_ Z Z').hom) ▷ (Y ⊗ X) ⊗≫
          (Z' ◁ passOne false Y a ≫ actFirst X (dualAct θ s' c)) := by
          rw [Iso.inv_hom_id]; monoidal
      _ = _ := by monoidal
  rw [coevaluation_dualAct, ← ht]
  calc _ = 𝟙 _ ⊗≫ Z' ◁ t ▷ 𝟙_ B ⊗≫ (Z' ⊗ Z) ◁ η_ Y X ⊗≫
        (Z' ◁ passOne false Y a ≫ actFirst X (dualAct θ s' c)) := by monoidal
    _ = 𝟙 _ ⊗≫ Z' ◁ t ▷ 𝟙_ B ⊗≫ ((Z' ⊗ Z) ◁ η_ Y X ≫ (β_ Z Z').inv ▷ (Y ⊗ X)) ⊗≫
        (Z ◁ actFirst X (dualAct θ s' c) ≫ passOne false Y a) := by rw [h']; monoidal
    _ = 𝟙 _ ⊗≫ (Z' ◁ t ≫ (β_ Z Z').inv) ▷ 𝟙_ B ⊗≫
        (Z ◁ (Z' ◁ η_ Y X ≫ actFirst X (dualAct θ s' c)) ≫ passOne false Y a) := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [coevaluation_dualAct, ← ht']; monoidal

/-- An isomorphism of objects with its mate carries dual actions to each other. -/
theorem dualAct_conjAct [ExactPairing Y X] [ExactPairing Y' X'] {e : X ≅ X'} {f : Y ≅ Y'}
    (h : η_ Y X ≫ f.hom ▷ X = η_ Y' X' ≫ Y' ◁ e.inv) (a : Z ⊗ X ⟶ X) :
    dualAct (Y := Y') θ s (conjAct e a) = conjAct f (dualAct (Y := Y) θ s a) := by
  let E : Y ⊗ X ≅ Y' ⊗ X' := whiskerRightIso f X ≪≫ whiskerLeftIso Y' e
  have hE : η_ Y' X' ≫ E.inv = η_ Y X := by
    rw [Iso.comp_inv_eq, Iso.trans_hom, whiskerRightIso_hom, reassoc_of% h]
    simp
  have key : ∀ g : Z ⊗ Y ⊗ X ⟶ Y ⊗ X, Z ◁ η_ Y' X' ≫ conjAct E g = (Z ◁ η_ Y X ≫ g) ≫ E.hom :=
    fun g => by rw [conjAct, ← whiskerLeft_comp_assoc, hE, Category.assoc]
  have h₁ : passOne false Y' (conjAct e a) = conjAct E (passOne false Y a) := by
    rw [← conjAct_passOne, ← conjAct_passOne_left false f, ← conjAct_trans]
  have h₂ : actFirst X' (conjAct f (dualAct θ s a)) = conjAct E (actFirst X (dualAct θ s a)) := by
    rw [← conjAct_actFirst_right e, ← conjAct_actFirst, ← conjAct_trans]
  refine eq_of_coevaluation ((coevaluation_dualAct _).trans (Eq.trans ?_ (congrArg _ h₂.symm)))
  simp only [h₁, key, coevaluation_dualAct, Category.assoc]

/-- Dual objects of isomorphic ones, with the actions on them. -/
theorem exists_conjAct_dualAct [ExactPairing Y X] [ExactPairing Y' X'] (e : X ≅ X') :
    ∃ f : Y ≅ Y', ∀ (s : ℤˣ) (Z : B) (a : Z ⊗ X ⟶ X),
      dualAct (Y := Y') θ s (conjAct e a) = conjAct f (dualAct (Y := Y) θ s a) := by
  let p' : ExactPairing Y' X := exactPairingCongrRight e
  refine ⟨leftDualIso ‹_› p', fun s Z a => dualAct_conjAct ?_ a⟩
  exact (@coevaluation_comp_leftAdjointMate B _ _ X X ⟨Y'⟩ ⟨Y⟩ (𝟙 X)).trans
    ((congrArg _ (whiskerLeft_id _ _)).trans (Category.comp_id _))

/-- A full turn of an object turns its dual back. -/
theorem conjAct_dualAct_turn [RightRigidCategory B] (hθ : IsRibbon θ) [ExactPairing Y X]
    (a : Z ⊗ X ⟶ X) :
    conjAct (turnIso θ Y) (dualAct θ s (conjAct (turnIso θ X) a)) = dualAct θ s a := by
  let u : X ≅ (Yᘁ : B) := rightDualIso ‹_› HasRightDual.exact
  have hu : η_ Y X ≫ Y ◁ u.hom = η_ Y (Yᘁ : B) :=
    (@coevaluation_comp_rightAdjointMate B _ _ Y Y _ ⟨X⟩ (𝟙 Y)).trans
      ((congrArg _ (id_whiskerRight _ _)).trans (Category.comp_id _))
  have h : η_ Y (Yᘁ : B) ≫ Y ◁ θ.hom.app (Yᘁ : B) = η_ Y (Yᘁ : B) ≫ θ.hom.app Y ▷ (Yᘁ : B) :=
    (congrArg (_ ≫ Y ◁ ·) (hθ.2 Y).symm).trans (coevaluation_comp_rightAdjointMate _)
  have hu' : Y ◁ θ.hom.app X ≫ Y ◁ u.hom = Y ◁ u.hom ≫ Y ◁ θ.hom.app (Yᘁ : B) := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp]
    exact congrArg (Y ◁ ·) (θ.hom.naturality u.hom).symm
  refine ((congrArg _ (conjAct_symm _ _)).symm.trans
    (dualAct_conjAct (e := (turnIso θ X).symm) (f := turnIso θ Y) ?_ _)).symm
  refine (cancel_mono (Y ◁ u.hom)).1 ?_
  rw [Category.assoc, ← whisker_exchange, reassoc_of% hu]
  refine h.symm.trans ?_
  rw [← hu, Category.assoc, Category.assoc]
  exact congrArg _ hu'.symm

/-- The dual of an action of an algebra, for the product `m`. -/
theorem isAction_dualAct [ExactPairing Y X] {A : Mon B} {a : A.X ⊗ X ⟶ X} (h : IsAction A a)
    {t : A.X ⟶ A.X} (ht : t = if s = 1 then θ.inv.app A.X else 𝟙 A.X) (h₁ : η[A.X] ≫ t = η[A.X])
    {m : A.X ⊗ A.X ⟶ A.X} (hm : m ≫ t = A.X ◁ t ≫ (β_ A.X A.X).inv ≫ A.X ◁ t ≫ μ[A.X]) :
    η[A.X] ▷ Y ≫ dualAct θ s a = (λ_ Y).hom ∧
      m ▷ Y ≫ dualAct θ s a = (α_ _ _ Y).hom ≫ A.X ◁ dualAct θ s a ≫ dualAct θ s a := by
  have key := isAction_passOne (X := Y) h false
  refine ⟨eq_of_coevaluation (X := X) ?_, eq_of_coevaluation (X := X) ?_⟩
  · calc _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ η_ Y X ≫ η[A.X] ▷ (Y ⊗ X)) ⊗≫ dualAct θ s a ▷ X := by monoidal
      _ = 𝟙 _ ⊗≫ η[A.X] ▷ 𝟙_ B ⊗≫ (A.X ◁ η_ Y X ≫ actFirst X (dualAct θ s a)) := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ ((η[A.X] ≫ t) ▷ 𝟙_ B ≫ A.X ◁ η_ Y X) ≫ passOne false Y a := by
        rw [coevaluation_dualAct, ← ht]; monoidal
      _ = _ := by rw [h₁, ← whisker_exchange, Category.assoc, key.1]; monoidal
  · calc _ = 𝟙 _ ⊗≫ ((A.X ⊗ A.X) ◁ η_ Y X ≫ m ▷ (Y ⊗ X)) ⊗≫ dualAct θ s a ▷ X := by monoidal
      _ = 𝟙 _ ⊗≫ m ▷ 𝟙_ B ⊗≫ (A.X ◁ η_ Y X ≫ actFirst X (dualAct θ s a)) := by
        rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ (m ≫ t) ▷ 𝟙_ B ≫ A.X ◁ η_ Y X ≫ passOne false Y a := by
        rw [coevaluation_dualAct, ← ht]; monoidal
      _ = 𝟙 _ ⊗≫ (A.X ◁ t ≫ (β_ A.X A.X).inv ≫ A.X ◁ t) ▷ 𝟙_ B ⊗≫
          (μ[A.X] ▷ 𝟙_ B ≫ A.X ◁ η_ Y X) ≫ passOne false Y a := by rw [hm]; monoidal
      _ = 𝟙 _ ⊗≫ (A.X ◁ t ≫ (β_ A.X A.X).inv ≫ A.X ◁ t) ▷ 𝟙_ B ⊗≫
          (A.X ◁ (A.X ◁ η_ Y X ≫ passOne false Y a) ≫ passOne false Y a) := by
        rw [← whisker_exchange, Category.assoc, key.2]; monoidal
      _ = 𝟙 _ ⊗≫ (A.X ◁ (A.X ◁ η_ Y X ≫ actFirst X (dualAct θ s a)) ≫
          actFirst X (dualAct θ s a)) := by
        rw [coevaluation_dualAct_dualAct a a t t ht ht]; monoidal
      _ = _ := by monoidal

/-- The sign of an action on the dual object is the other one. -/
theorem isSignedAction_dualAct (hθ : IsTwist θ) [ExactPairing Y X] {A : Mon B} {a : A.X ⊗ X ⟶ X}
    (h : IsSignedAction A s a) : IsSignedAction A (-s) (dualAct (Y := Y) θ s a) := by
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · obtain rfl := neg_eq_iff_eq_neg.1 hs
    refine isAction_dualAct (t := 𝟙 _) (h.2 rfl) (if_neg (by decide)).symm (Category.comp_id _) ?_
    change μ[A.X] ≫ 𝟙 A.X = A.X ◁ 𝟙 A.X ≫ (β_ A.X A.X).inv ≫ A.X ◁ 𝟙 A.X ≫ (β_ A.X A.X).hom ≫ μ[A.X]
    simp
  · obtain rfl := neg_injective hs
    refine isAction_dualAct (h.1 rfl) (if_pos rfl).symm (comp_turnIso_inv hθ η[A.X]) ?_
    have key {t t' : A.X ⟶ A.X} {d d' : A.X ⊗ A.X ⟶ A.X ⊗ A.X} (ht : t' ≫ t = 𝟙 _)
        (hd : d ≫ d' = 𝟙 _) (h : d = (β_ A.X A.X).hom ≫ (β_ A.X A.X).hom ≫ (t ⊗ₘ t)) :
        A.X ◁ t' ≫ (β_ A.X A.X).inv ≫ A.X ◁ t' = (β_ A.X A.X).hom ≫ d' := by
      have e : (A.X ◁ t' ≫ (β_ A.X A.X).inv ≫ A.X ◁ t') ≫ d = (β_ A.X A.X).hom := by
        rw [h, Category.assoc, Category.assoc, BraidedCategory.braiding_naturality_right_assoc,
          Iso.inv_hom_id_assoc, ← BraidedCategory.braiding_naturality, ← tensorHom_def'_assoc,
          tensorHom_comp_tensorHom_assoc, ht, id_tensorHom_id, Category.id_comp]
      rw [← e, Category.assoc, hd, Category.comp_id]
    have h₁ : μ[A.X] ≫ θ.inv.app A.X = θ.inv.app (A.X ⊗ A.X) ≫ μ[A.X] := θ.inv.naturality μ[A.X]
    have h₂ := congrArg (· ≫ μ[A.X]) (key (θ.inv_hom_id_app A.X) (θ.hom_inv_id_app (A.X ⊗ A.X))
      (hθ A.X A.X))
    simp only [Category.assoc] at h₂
    exact (Category.assoc _ _ _).trans ((congrArg ((β_ A.X A.X).hom ≫ ·) h₁).trans h₂.symm)

/-- Actions that commute up to the braiding do so in the reverse order on the dual object. -/
theorem braidCommute_dualAct [ExactPairing Y X] {s' : ℤˣ} {a : Z ⊗ X ⟶ X} {c : Z' ⊗ X ⟶ X}
    (h : BraidCommute a c) : BraidCommute (dualAct (Y := Y) θ s' c) (dualAct (Y := Y) θ s a) := by
  have key := braidCommute_passOne (X := Y) h (b := false) (b' := false) (.inr rfl)
  obtain ⟨t, ht⟩ : ∃ t : Z ⟶ Z, t = if s = 1 then θ.inv.app Z else 𝟙 Z := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t : Z' ⟶ Z', t = if s' = 1 then θ.inv.app Z' else 𝟙 Z' := ⟨_, rfl⟩
  have e : Z ◁ t' ≫ (β_ Z' Z).inv ≫ Z' ◁ t ≫ (β_ Z' Z).hom =
      (β_ Z Z').hom ≫ Z' ◁ t ≫ (β_ Z Z').inv ≫ Z ◁ t' := by
    rw [BraidedCategory.braiding_naturality_right, Iso.inv_hom_id_assoc, whisker_exchange,
      ← BraidedCategory.braiding_naturality_left_assoc, Iso.hom_inv_id_assoc]
  rw [BraidCommute] at key ⊢
  refine (cancel_epi (α_ Z Z' Y).hom).1 (eq_of_coevaluation (X := X) ?_)
  calc _ = 𝟙 _ ⊗≫ (Z ◁ (Z' ◁ η_ Y X ≫ actFirst X (dualAct θ s' c)) ≫
        actFirst X (dualAct θ s a)) := by monoidal
    _ = 𝟙 _ ⊗≫ (Z ◁ t' ≫ (β_ Z' Z).inv ≫ Z' ◁ t) ▷ 𝟙_ B ⊗≫ (Z' ⊗ Z) ◁ η_ Y X ⊗≫
        (Z' ◁ passOne false Y a ≫ passOne false Y c) := by
      rw [coevaluation_dualAct_dualAct c a t' t ht' ht]; monoidal
    _ = 𝟙 _ ⊗≫ (Z ◁ t' ≫ (β_ Z' Z).inv ≫ Z' ◁ t) ▷ 𝟙_ B ⊗≫
        ((Z' ⊗ Z) ◁ η_ Y X ≫ (β_ Z' Z).hom ▷ (Y ⊗ X)) ⊗≫
          (Z ◁ passOne false Y c ≫ passOne false Y a) := by rw [key]; monoidal
    _ = 𝟙 _ ⊗≫ (Z ◁ t' ≫ (β_ Z' Z).inv ≫ Z' ◁ t ≫ (β_ Z' Z).hom) ▷ 𝟙_ B ⊗≫
        (Z ◁ (Z' ◁ η_ Y X ≫ passOne false Y c) ≫ passOne false Y a) := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ Z Z').hom ▷ 𝟙_ B ⊗≫ (Z' ◁ (Z ◁ η_ Y X ≫ actFirst X (dualAct θ s a)) ≫
        actFirst X (dualAct θ s' c)) := by
      rw [coevaluation_dualAct_dualAct a c t t' ht ht', e]; monoidal
    _ = 𝟙 _ ⊗≫ ((β_ Z Z').hom ▷ 𝟙_ B ≫ (Z' ⊗ Z) ◁ η_ Y X) ⊗≫ (Z' ◁ actFirst X (dualAct θ s a) ≫
        actFirst X (dualAct θ s' c)) := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

section Frobenius

variable {A : B} [FrobeniusObj A]
  (hA : θ.hom.app A ▷ A ≫ (β_ A A).hom ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A])

attribute [local instance] selfPairing

include hA in
/-- Multiplication from the left is dual to that from the right, -/
theorem dualAct_mul : dualAct θ 1 μ[A] = (β_ A A).hom ≫ μ[A] := by
  have key {t t' : A ⟶ A} (ht : t' ≫ t = 𝟙 A) : t' ▷ 𝟙_ B ≫ A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫
      (t ▷ A ≫ (β_ A A).hom ≫ μ[A]) ▷ A = A ◁ (η[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫
        ((β_ A A).hom ≫ μ[A]) ▷ A := by
    rw [← whisker_exchange_assoc, associator_inv_naturality_left_assoc, ← comp_whiskerRight,
      ← comp_whiskerRight_assoc, ht, id_whiskerRight, Category.id_comp]
  exact eq_of_coevaluation ((coevaluation_dualAct μ[A]).trans ((congrArg (θ.inv.app A ▷ 𝟙_ B ≫ ·)
    (copairing_rotate (A := A) (t := θ.hom.app A) hA).symm).trans (key (θ.inv_hom_id_app A))))

/-- and the other way round. -/
theorem dualAct_regularAct : dualAct θ (-1) ((β_ A A).hom ≫ μ[A]) = μ[A] := by
  refine eq_of_coevaluation ((coevaluation_dualAct _).trans ?_)
  rw [if_neg (by decide), id_whiskerRight, Category.id_comp]
  exact copairing_slide.symm

end Frobenius

end FurtherNotions.RTDefect

end
