import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.AbsorbedFermion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.IsingMonodromy
import Canon.Lemmas.SatakeTheory.Unique.SimpleScalars

/-!
# An object of charge one is central

Let a braided fusion category have the lines of a fermion and one more simple object, of charge one,
and crossings with these lines. The object is central if the double braiding of its square is
`exp (- π i / 4)` at the unit. We test this on simple objects. For the object itself we compare the
two actions of the fermion on its square, which the braiding exchanges.

## Main result

* `FurtherProofs.EmergentFermions.LineCrossing.isCentral_of_monodromy`
-/

universe v u

open CategoryTheory MonoidalCategory Limits StatementNotions Supercocycle Supersimplex

namespace FurtherProofs.EmergentFermions

theorem root_neg_one_mul_self : (root (-1) * root (-1) : ℂ) = -Complex.I := by
  have h : root (-1) = eighthRoot⁻¹ := by simpa using (eighthRoot_zpow (-1)).symm
  rw [← Units.val_mul, h, ← mul_inv, ← sq, eighthRoot_sq, Units.val_inv_eq_inv_val]
  exact Complex.inv_I

/-- A map from an object that acts on its target comes from a map from the unit. -/
theorem act_comp_act {M : Type u} [Category.{v} M] [MonoidalCategory M] {L Z : M}
    {d : L ⊗ L ≅ 𝟙_ M} (hd : d.hom ▷ L ≫ (λ_ L).hom = (α_ L L L).hom ≫ L ◁ d.hom ≫ (ρ_ L).hom)
    {A : Z ⊗ L ⟶ Z} (hA : A ▷ L ≫ A = (α_ Z L L).hom ≫ Z ◁ d.hom ≫ (ρ_ Z).hom) (s : L ⟶ Z) :
    (d.inv ≫ s ▷ L ≫ A) ▷ L ≫ A = (λ_ L).hom ≫ s := by
  calc
    _ = d.inv ▷ L ≫ ((α_ L L L).hom ≫ L ◁ d.hom ≫ (ρ_ L).hom) ≫ s := by
      rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, hA,
        associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
      simp
    _ = _ := by
      rw [← hd]
      simp

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M}

section Additive

variable [MonoidalPreadditive M]

/-- Maps out of a product agree if they agree on the simple subobjects of the first factor. -/
theorem whiskerRight_hom_ext [TensorCat.IsSemisimple M] {σ : M}
    (hall : ∀ X : M, Simple X → (∃ a, Nonempty (X ≅ F.line a)) ∨ Nonempty (X ≅ σ)) {X W V : M}
    {f g : X ⊗ W ⟶ V} (h : ∀ a (s : F.line a ⟶ X), s ▷ W ≫ f = s ▷ W ≫ g)
    (h' : ∀ s : σ ⟶ X, s ▷ W ≫ f = s ▷ W ≫ g) : f = g := by
  refine SatakeTheory.tensor_hom_ext_simple fun S T hS _ s t => ?_
  have key {S' : M} (i : S ≅ S') (h : (i.inv ≫ s) ▷ W ≫ f = (i.inv ≫ s) ▷ W ≫ g) :
      (s ⊗ₘ t) ≫ f = (s ⊗ₘ t) ≫ g := by
    rw [comp_whiskerRight, Category.assoc, Category.assoc, cancel_epi] at h
    rw [MonoidalCategory.tensorHom_def', Category.assoc, Category.assoc, h]
  obtain ⟨a, ⟨i⟩⟩ | ⟨⟨i⟩⟩ := hall S hS
  · exact key i (h a _)
  · exact key i (h' _)

/-- There are no maps between objects of different charges. -/
theorem FermionLines.HasCharge.hom_eq_zero {X Y : M} {e e' : ZMod 2} (hX : F.HasCharge e X)
    (hY : F.HasCharge e' Y) (h : e ≠ e') (f : X ⟶ Y) : f = 0 := by
  refine eq_of_whiskerRight_eq F.square ?_
  have h₁ : sign e • f ▷ F.line 1 = sign e' • f ▷ F.line 1 := by
    calc
      _ = ((β_ X (F.line 1)).hom ≫ (β_ (F.line 1) X).hom) ≫ f ▷ F.line 1 := by
        rw [hX, Linear.smul_comp, Category.id_comp]
      _ = f ▷ F.line 1 ≫ (β_ Y (F.line 1)).hom ≫ (β_ (F.line 1) Y).hom := by simp
      _ = _ := by rw [hY, Linear.comp_smul, Category.comp_id]
  have h₂ : sign e - sign e' ≠ 0 := by
    obtain rfl | rfl := bit_cases e <;> obtain rfl | rfl := bit_cases e'
    · exact absurd rfl h
    · norm_num
    · norm_num
    · exact absurd rfl h
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero_iff_right h₂] at h₁
  simpa using h₁

end Additive

namespace LineCrossing

variable (P : LineCrossing F) {σ : M} (hσ : F.HasCharge 1 σ)

theorem absorb_one (h : F.Carries 1 σ 1 0) : (P.absorb hσ 1).hom =
    (root (-1) : ℂ) • (P.cross 1 σ h).hom ≫ F.unit.inv ▷ σ ≫ (λ_ σ).hom := by
  have h₁ : (lift 1 : ZMod 8) = 1 := rfl
  simp [absorb, h₁]

/-- An object passes an object of charge one that absorbs a line if its subobjects do. -/
theorem whiskerRight_comp_absorb {b' b : ZMod 2} {S X : M} (s : S ⟶ X) (hS : F.Carries 1 S b' b)
    (hX : F.Carries 1 X b' b) (h : Scales 1 (P.absorb hσ b').hom (P.absorb hσ b).hom
      (crossPair (β_ σ S).symm (P.cross 1 S hS)) (β_ S σ)) :
    s ▷ (σ ⊗ F.line b') ≫ X ◁ (P.absorb hσ b').hom ≫ (β_ X σ).hom = s ▷ (σ ⊗ F.line b') ≫
      ((1 : ℂ) • (crossPair (β_ σ X).symm (P.cross 1 X hX)).hom ≫ (P.absorb hσ b).hom ▷ X) := by
  have h₁ : s ▷ F.line b' ≫ (P.cross 1 X hX).hom = (P.cross 1 S hS).hom ≫ F.line b ◁ s :=
    P.cross_natural s hS hX
  unfold Scales at h
  rw [← whisker_exchange_assoc, BraidedCategory.braiding_naturality_left, reassoc_of% h, one_smul,
    one_smul, Category.assoc, ← whisker_exchange, crossPair_hom, crossPair_hom, Iso.symm_hom,
    Iso.symm_hom]
  calc
    _ = 𝟙 _ ⊗≫ (β_ σ S).inv ▷ F.line b' ⊗≫ σ ◁ ((P.cross 1 S hS).hom ≫ F.line b ◁ s) ⊗≫
        (P.absorb hσ b).hom ▷ X := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((β_ σ S).inv ≫ σ ◁ s) ▷ F.line b' ⊗≫ σ ◁ (P.cross 1 X hX).hom ⊗≫
        (P.absorb hσ b).hom ▷ X := by
      rw [← h₁]
      monoidal
    _ = _ := by
      rw [← BraidedCategory.braiding_inv_naturality_left]
      monoidal

section Linear

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M]

/-- An object of charge one absorbs two fermions by their product. -/
theorem absorb_absorb : (P.absorb hσ 1).hom ▷ F.line 1 ≫ (P.absorb hσ 1).hom =
    (α_ σ _ _).hom ≫ σ ◁ F.square.hom ≫ (ρ_ σ).hom := by
  have h₁ : F.Carries 1 σ 1 0 := hσ.carries (by simp)
  have h₂ : F.Carries 0 σ 0 0 := hσ.carries (by simp)
  have h := P.cross_mul hσ h₁ h₁ (s' := 0) (s := 0)
    (hσ.carries (by simp [CharTwo.add_self_eq_zero])) (CharTwo.add_self_eq_zero 1) (zero_add 0)
  rw [P.cross_congr (CharTwo.add_self_eq_zero 1) _ h₂, P.cross_zero] at h
  have h₃ : (crossPair (P.cross 1 σ h₁) (P.cross 1 σ h₁)).hom ≫ (F.mul (zero_add 0)).hom ▷ σ =
      Complex.I • σ ◁ (F.mul (CharTwo.add_self_eq_zero 1)).hom ≫ (β_ σ (F.line 0)).hom := by
    rw [h]
    simp [smul_smul]
  have h₄ : (β_ σ (F.line 0)).hom ≫ F.unit.inv ▷ σ ≫ (λ_ σ).hom = σ ◁ F.unit.inv ≫ (ρ_ σ).hom := by
    rw [← BraidedCategory.braiding_naturality_right_assoc]
    simp
  rw [P.absorb_one hσ h₁]
  generalize P.cross 1 σ h₁ = T at *
  calc
    _ = (root (-1) * root (-1) : ℂ) • (𝟙 _ ⊗≫ T.hom ▷ F.line 1 ⊗≫
        (F.unit.inv ▷ (σ ⊗ F.line 1) ≫ 𝟙_ M ◁ T.hom) ⊗≫ F.unit.inv ▷ σ ≫ (λ_ σ).hom) := by
      simp [smul_smul, monoidalComp]
    _ = (root (-1) * root (-1) : ℂ) • ((α_ _ _ _).hom ≫ ((crossPair T T).hom ≫
        (F.mul (zero_add 0)).hom ▷ σ) ≫ F.unit.inv ▷ σ ≫ (λ_ σ).hom) := by
      rw [← whisker_exchange, F.mul_zero_left, crossPair_hom]
      congr 1
      monoidal
    _ = _ := by
      rw [h₃, root_neg_one_mul_self, Linear.smul_comp, Category.assoc, h₄]
      simp [smul_smul, FermionLines.square]

/-- When an object of charge one absorbs a fermion and creates it again, they cross. -/
theorem absorb_comp_cross (h : F.Carries 1 σ 0 1) : (root (-1) : ℂ) • (P.absorb hσ 1).hom ≫
    (ρ_ σ).inv ≫ σ ◁ F.unit.hom ≫ (P.cross 1 σ h).hom = (β_ σ (F.line 1)).hom := by
  have h₁ : F.Carries 1 σ 1 0 := hσ.carries (by simp)
  have h₂ : F.Carries 0 σ 1 1 := hσ.carries (by simp)
  have h₃ := P.cross_mul hσ h₁ h₂ (s' := 0) (s := 1)
    (hσ.carries (by simp [CharTwo.add_self_eq_zero])) (CharTwo.add_self_eq_zero 1) (zero_add 1)
  rw [P.cross_congr (add_zero 1) _ h, P.cross_zero] at h₃
  rw [← cancel_epi ((P.absorb hσ 1).hom ▷ F.line 1)]
  calc
    _ = (root (-1) : ℂ) • (α_ _ _ _).hom ≫ σ ◁ (F.mul (CharTwo.add_self_eq_zero 1)).hom ≫
        (P.cross 1 σ h).hom := by
      rw [Linear.comp_smul, ← Category.assoc, P.absorb_absorb]
      simp [FermionLines.square]
    _ = _ := by
      have h₄ : (sign (1 * 0 * 0) * if (1 : ZMod 2) * 1 * 0 = 0 then 1 else -Complex.I) = 1 := by
        simp
      rw [h₃, h₄, one_smul, P.absorb_one hσ h₁, F.mul_zero_left, crossPair_hom,
        MonoidalLinear.smul_whiskerRight, Linear.smul_comp]
      generalize P.cross 1 σ h₁ = T
      congr 1
      calc
        _ = T.hom ▷ F.line 1 ⊗≫ (F.line 0 ◁ (β_ σ (F.line 1)).hom ≫
            F.unit.inv ▷ (F.line 1 ⊗ σ)) ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by
          rw [whisker_exchange]
          monoidal

/-- The actions of the fermion on the factors of the square of an object of charge one agree on the
maps from the unit, up to the imaginary unit. -/
theorem comp_actFirst_absorb (f : 𝟙_ M ⟶ σ ⊗ σ) :
    f ▷ F.line 1 ≫ actFirst (P.absorb hσ 1).hom σ =
      Complex.I • f ▷ F.line 1 ≫ actSecond σ (P.absorb hσ 1).hom := by
  have h₁ : F.Carries 1 σ 1 0 := hσ.carries (by simp)
  have h₂ : F.Carries 1 σ 0 1 := hσ.carries (by simp [CharTwo.add_self_eq_zero])
  have h₃ : F.Carries 1 (σ ⊗ σ) 1 1 := (hσ.tensor hσ).carries (by simp [CharTwo.add_self_eq_zero])
  have h₄ : F.Carries 1 (𝟙_ M) 1 1 := F.hasCharge_unit.carries (by simp)
  have h₅ : (P.absorb hσ 1).inv ≫ (β_ σ (F.line 1)).hom =
      (root (-1) : ℂ) • (ρ_ σ).inv ≫ σ ◁ F.unit.hom ≫ (P.cross 1 σ h₂).hom := by
    rw [← P.absorb_comp_cross hσ h₂]
    simp
  rw [← cancel_mono (((P.absorb hσ 1).inv ≫ (β_ σ (F.line 1)).hom) ▷ σ ≫ (α_ _ _ _).hom)]
  calc
    _ = f ▷ F.line 1 ≫ (β_ (σ ⊗ σ) (F.line 1)).hom := by
      simp [actFirst, BraidedCategory.braiding_tensor_left_hom]
    _ = f ▷ F.line 1 ≫ (P.cross 1 (σ ⊗ σ) h₃).hom := by
      rw [P.cross_natural f h₄ h₃, P.cross_unit, BraidedCategory.braiding_naturality_left,
        braiding_tensorUnit_left]
      simp
    _ = (Complex.I * (root (-1) * root (-1))) • f ▷ F.line 1 ≫
        (crossTensor (P.cross 1 σ h₂) (P.cross 1 σ h₁)).hom := by
      rw [root_neg_one_mul_self, P.cross_tensor h₂ h₁ h₃]
      simp
    _ = (Complex.I * (root (-1) * root (-1))) • (f ▷ F.line 1 ⊗≫ σ ◁ (P.cross 1 σ h₁).hom ⊗≫
        σ ◁ (F.unit.inv ≫ F.unit.hom) ▷ σ ⊗≫ (P.cross 1 σ h₂).hom ▷ σ ⊗≫ 𝟙 _) := by
      rw [F.unit.inv_hom_id, crossTensor_hom]
      congr 1
      monoidal
    _ = _ := by
      rw [h₅, P.absorb_one hσ h₁]
      simp only [actSecond, MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
        Linear.smul_comp, Linear.comp_smul, smul_smul]
      refine congrArg₂ (· • ·) (by ring) ?_
      monoidal

/-- The braiding of the square of an object of charge one before and after an action of the
fermion. -/
theorem braiding_comp_actSecond_comp_braiding [TensorCat.IsSemisimple M]
    (hall : ∀ X : M, Simple X → (∃ a, Nonempty (X ≅ F.line a)) ∨ Nonempty (X ≅ σ))
    (h : ∀ f : 𝟙_ M ⟶ σ ⊗ σ, f ≫ (β_ σ σ).hom ≫ (β_ σ σ).hom = (root (-1) : ℂ) • f) :
    (root (-1) : ℂ) • (β_ σ σ).hom ▷ F.line 1 ≫ actSecond σ (P.absorb hσ 1).hom ≫ (β_ σ σ).hom =
      actSecond σ (P.absorb hσ 1).hom := by
  have h₀ := actSecond_actSecond (X := σ) ((P.absorb_absorb hσ).trans (one_smul ℂ _).symm)
  rw [one_smul] at h₀
  have h₁ (f : 𝟙_ M ⟶ σ ⊗ σ) : (root (-1) : ℂ) • f ▷ F.line 1 ≫ (β_ σ σ).hom ▷ F.line 1 ≫
      actSecond σ (P.absorb hσ 1).hom ≫ (β_ σ σ).hom =
        f ▷ F.line 1 ≫ actSecond σ (P.absorb hσ 1).hom := by
    calc
      _ = (root (-1) : ℂ) • (f ≫ (β_ σ σ).hom ≫ (β_ σ σ).hom) ▷ F.line 1 ≫
          actFirst (P.absorb hσ 1).hom σ := by
        rw [actSecond_braiding]
        simp
      _ = _ := by
        rw [h, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, comp_actFirst_absorb, smul_smul,
          smul_smul, root_neg_one_mul_self]
        simp
  generalize actSecond σ (P.absorb hσ 1).hom = A at *
  refine whiskerRight_hom_ext hall (fun a s => ?_) fun s => ?_
  · obtain rfl | rfl := bit_cases a
    · rw [← cancel_epi (F.unit.hom ▷ F.line 1)]
      simpa using h₁ (F.unit.hom ≫ s)
    · obtain ⟨f, rfl⟩ : ∃ f : 𝟙_ M ⟶ σ ⊗ σ, s = (λ_ (F.line 1)).inv ≫ f ▷ F.line 1 ≫ A := by
        refine ⟨F.square.inv ≫ s ▷ F.line 1 ≫ A, ?_⟩
        rw [act_comp_act F.square_whiskerRight h₀, Iso.inv_hom_id_assoc]
      have h₂ := h₁ (f ≫ (β_ σ σ).inv)
      rw [comp_whiskerRight, Category.assoc, inv_hom_whiskerRight_assoc] at h₂
      calc
        _ = (λ_ _).inv ▷ F.line 1 ≫ ((root (-1) : ℂ) • f ▷ F.line 1 ≫ A ≫ (β_ σ σ).hom) ▷
            F.line 1 ≫ A ≫ (β_ σ σ).hom := by
          simp
        _ = (λ_ _).inv ▷ F.line 1 ≫ f ▷ F.line 1 ▷ F.line 1 ≫
            (β_ σ σ).inv ▷ F.line 1 ▷ F.line 1 ≫ (A ▷ F.line 1 ≫ A) ≫ (β_ σ σ).hom := by
          rw [h₂]
          simp
        _ = (λ_ _).inv ▷ F.line 1 ≫ f ▷ F.line 1 ▷ F.line 1 ≫ A ▷ F.line 1 ≫ A := by
          rw [h₀, Category.assoc, Category.assoc, associator_naturality_left_assoc,
            ← whisker_exchange_assoc, rightUnitor_naturality_assoc, Iso.inv_hom_id,
            Category.comp_id]
        _ = _ := by simp
  · rw [hσ.hom_eq_zero (hσ.tensor hσ) (by decide) s]
    simp

/-- The lines pass an object of charge one that absorbs a line. -/
theorem scales_absorb_line {b' b : ZMod 2} (a : ZMod 2) (hb : b' = b)
    (h : F.Carries 1 (F.line a) b' b) :
    Scales 1 (P.absorb hσ b').hom (P.absorb hσ b).hom
      (crossPair (β_ σ (F.line a)).symm (P.cross 1 (F.line a) h)) (β_ (F.line a) σ) := by
  subst hb
  have h₁ : (β_ (F.line a) σ).hom = sign (1 * a) • (β_ σ (F.line a)).inv := by
    rw [← cancel_epi (β_ σ (F.line a)).hom, Linear.comp_smul, Iso.hom_inv_id, hσ.braiding_hom]
    simp
  unfold Scales
  rw [one_smul, crossPair_hom, P.cross_line, BraidedCategory.braiding_naturality_right,
    BraidedCategory.braiding_tensor_right_hom, h₁]
  simp

/-- An object of charge one passes itself when it absorbs a line. -/
theorem scales_absorb_self {b' b : ZMod 2} (hb : b' = b + 1) (h : F.Carries 1 σ b' b)
    (h₀ : (root (-1) : ℂ) • (β_ σ σ).hom ▷ F.line 1 ≫ actSecond σ (P.absorb hσ 1).hom ≫
      (β_ σ σ).hom = actSecond σ (P.absorb hσ 1).hom) :
    Scales 1 (P.absorb hσ b').hom (P.absorb hσ b).hom
      (crossPair (β_ σ σ).symm (P.cross 1 σ h)) (β_ σ σ) := by
  unfold Scales
  rw [one_smul, crossPair_hom]
  obtain rfl | rfl := bit_cases b
  · obtain rfl : b' = 1 := hb
    rw [← cancel_epi ((β_ σ σ).hom ▷ F.line 1 ≫ (α_ _ _ _).hom)]
    refine smul_right_injective _ (Units.ne_zero (root (-1))) ?_
    calc
      _ = actSecond σ (P.absorb hσ 1).hom := by
        rw [← h₀]
        simp [actSecond]
      _ = (root (-1) : ℂ) • ((α_ _ _ _).hom ≫ σ ◁ (P.cross 1 σ h).hom ≫ (α_ _ _ _).inv ≫
          (P.absorb hσ 0).hom ▷ σ) := by
        rw [P.absorb_one hσ h, P.absorb_zero, actSecond, MonoidalLinear.whiskerLeft_smul,
          Linear.comp_smul]
        congr 1
        monoidal
      _ = _ := by simp
  · obtain rfl : b' = 0 := hb.trans (CharTwo.add_self_eq_zero 1)
    rw [← cancel_epi ((α_ _ _ _).hom ≫ σ ◁ ((P.absorb hσ 1).hom ≫ (ρ_ σ).inv ≫ σ ◁ F.unit.hom) ≫
      (α_ _ _ _).inv ≫ (β_ σ σ).hom ▷ F.line 0 ≫ (α_ _ _ _).hom)]
    refine smul_right_injective _ (Units.ne_zero (root (-1))) ?_
    calc
      _ = (root (-1) : ℂ) • (𝟙 _ ⊗≫ σ ◁ (P.absorb hσ 1).hom ⊗≫
          ((σ ⊗ σ) ◁ F.unit.hom ≫ (β_ σ σ).hom ▷ F.line 0) ⊗≫ (σ ⊗ σ) ◁ F.unit.inv ⊗≫
            (β_ σ σ).hom) := by
        rw [P.absorb_zero]
        congr 1
        monoidal
      _ = (root (-1) : ℂ) • actSecond σ (P.absorb hσ 1).hom ≫ (β_ σ σ).hom ≫ (β_ σ σ).hom := by
        rw [whisker_exchange]
        simp [monoidalComp, actSecond]
      _ = actFirst (P.absorb hσ 1).hom σ := by
        rw [← cancel_epi ((β_ σ σ).hom ▷ F.line 1), ← actSecond_braiding]
        simpa using congr($h₀ ≫ (β_ σ σ).hom)
      _ = _ := by
        rw [actFirst, ← P.absorb_comp_cross hσ h]
        simp

end Linear

/-- **An object of charge one is central** if the double braiding of its square is
`exp (- π i / 4)` at the unit and the other simple objects are lines. -/
theorem isCentral_of_monodromy [TensorCat.IsFusion ℂ M]
    (hall : ∀ X : M, Simple X → (∃ a, Nonempty (X ≅ F.line a)) ∨ Nonempty (X ≅ σ))
    (h : ∀ f : 𝟙_ M ⟶ σ ⊗ σ, f ≫ (β_ σ σ).hom ≫ (β_ σ σ).hom = (root (-1) : ℂ) • f) :
    P.IsCentral hσ := by
  have := TensorCat.IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := M)
  have := TensorCat.IsMultitensor.monoidalLinear (k := ℂ) (C := M)
  have h₀ := P.braiding_comp_actSecond_comp_braiding hσ hall h
  intro b' b X hX
  obtain h₁ | ⟨e, he, hb⟩ := id hX
  · exact (isZero_tensor_left h₁ _).eq_of_src _ _
  obtain rfl | rfl := bit_cases e
  · refine whiskerRight_hom_ext hall (fun a s => P.whiskerRight_comp_absorb hσ s
      ((F.hasCharge_line a).carries hb) hX (P.scales_absorb_line hσ a (by simpa using hb) _))
      fun s => ?_
    rw [hσ.hom_eq_zero he (by decide) s]
    simp
  · refine whiskerRight_hom_ext hall (fun a s => ?_) fun s => P.whiskerRight_comp_absorb hσ s
      (hσ.carries hb) hX (P.scales_absorb_self hσ (by simpa using hb) _ h₀)
    rw [(F.hasCharge_line a).hom_eq_zero he (by decide) s]
    simp

end LineCrossing

end FurtherProofs.EmergentFermions
