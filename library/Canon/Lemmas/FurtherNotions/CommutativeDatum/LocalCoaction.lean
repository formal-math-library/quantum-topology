/-
The coactions of a commutative Frobenius algebra on its local modules.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.Coaction
import Canon.Lemmas.FurtherNotions.CommutativeDatum
import Canon.TensorCat.LocalModule.Braided

/-!
# The coactions on a local module

A local module `M` over a commutative Frobenius algebra `A` carries a right action, the left action
through the braiding, and the two coactions that the copairing gives.  Both braidings carry one
coaction to the other, so every diagram with one `M`-line passes through them.

## Main definitions

* `FurtherNotions.CommutativeDatum.leftAct M`: the left action.
* `FurtherNotions.CommutativeDatum.coactLeft M`, `coactRight M`: the coactions.

## Main results

* `FurtherNotions.CommutativeDatum.coactRight_crossLeftwards`: the braiding carries the right coaction
  to the left one.
* `FurtherNotions.CommutativeDatum.act_coactLeft_first`: a factor may pass `M` in the coaction.
-/

universe v u

noncomputable section

namespace FurtherNotions.CommutativeDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C}
  [FrobeniusObj A] (M : LocalMod A)

/-- The left action on a local module, through the braiding. -/
def leftAct : A ⊗ M.X ⟶ M.X :=
  (β_ A M.X).hom ≫ M.act

/-- The coaction on a local module from the left. -/
def coactLeft : M.X ⟶ A ⊗ M.X :=
  coLeft (leftAct M)

/-- The coaction on a local module from the right. -/
def coactRight : M.X ⟶ M.X ⊗ A :=
  coRight M.act

/-- The left action is also the one through the inverse braiding. -/
theorem leftAct_eq : leftAct M = (β_ M.X A).inv ≫ M.act :=
  M.lact_eq_inv

/-- Either braiding carries the left action to the right one. -/
theorem crossLeftwards_leftAct (ov : Bool) :
    (crossLeftwards ov A M.X).hom ≫ leftAct M = M.act := by
  cases ov
  · change (β_ M.X A).hom ≫ leftAct M = M.act
    rw [leftAct_eq, Iso.hom_inv_id_assoc]
  · change (β_ A M.X).inv ≫ leftAct M = M.act
    rw [leftAct, Iso.inv_hom_id_assoc]

/-- The unit acts from the left as the identity. -/
theorem one_leftAct : η[A] ▷ M.X ≫ leftAct M = (λ_ M.X).hom :=
  M.lact_one

variable [IsCommMonObj A]

/-- The left action is associative. -/
theorem mul_leftAct : μ[A] ▷ M.X ≫ leftAct M = (α_ A A M.X).hom ≫ A ◁ leftAct M ≫ leftAct M :=
  M.lact_mul

/-- The two actions commute. -/
theorem leftAct_act : leftAct M ▷ A ≫ M.act = (α_ A M.X A).hom ≫ A ◁ M.act ≫ leftAct M :=
  M.lact_act

/-- The right coaction is linear for the left action. -/
@[reassoc]
theorem leftAct_coactRight : leftAct M ≫ coactRight M =
    A ◁ coactRight M ≫ (α_ A M.X A).inv ≫ leftAct M ▷ A := by
  have h := coRight_natural (r := actSecondRight M.act A) (r' := M.act) (f := leftAct M)
    (by rw [actSecondRight, leftAct_act, Category.assoc])
  rw [coRight_actSecondRight, Category.assoc] at h
  exact h

/-- The left coaction is linear for the right action. -/
@[reassoc]
theorem act_coactLeft : M.act ≫ coactLeft M =
    coactLeft M ▷ A ≫ (α_ A M.X A).hom ≫ A ◁ M.act := by
  have h := coLeft_natural (l := actFirstLeft (leftAct M) A) (l' := leftAct M) (f := M.act)
    (by rw [actFirstLeft, Category.assoc, leftAct_act, Iso.inv_hom_id_assoc])
  rw [coLeft_actFirstLeft, Category.assoc] at h
  exact h

/-- The left coaction is linear for the left action. -/
@[reassoc]
theorem leftAct_coactLeft : leftAct M ≫ coactLeft M =
    A ◁ coactLeft M ≫ (α_ A A M.X).inv ≫ μ[A] ▷ M.X :=
  (act_coLeft (mul_leftAct M)).trans (coLeft_contraction _ _).symm

omit [IsCommMonObj A] in
/-- The right coaction is linear for the right action. -/
@[reassoc]
theorem act_coactRight : M.act ≫ coactRight M =
    coactRight M ▷ A ≫ (α_ M.X A A).hom ≫ M.X ◁ μ[A] :=
  (act_coRight M.act_mul).trans (coRight_contraction _ _).symm

omit [IsCommMonObj A] in
/-- The right action and the right coaction, through the comultiplication. -/
@[reassoc]
theorem act_coactRight_comul :
    M.act ≫ coactRight M = M.X ◁ Δ[A] ≫ (α_ M.X A A).inv ≫ M.act ▷ A := by
  rw [show M.act ≫ coactRight M = contraction M.act μ[A] from act_coRight M.act_mul,
    ← coLeft_contraction, coLeft, copairing_mul_right]

/-- The two coactions commute. -/
@[reassoc]
theorem coactRight_coactLeft : coactRight M ≫ coactLeft M ▷ A ≫ (α_ A M.X A).hom =
    coactLeft M ≫ A ◁ coactRight M := by
  have h := coRight_natural (r := M.act) (r' := actSecondRight M.act A) (f := coactLeft M)
    (by rw [actSecondRight, act_coactLeft])
  rw [coRight_actSecondRight] at h
  change coRight M.act ≫ _ = _ ≫ A ◁ coRight M.act
  rw [← reassoc_of% h]
  simp

/-- The left coaction is coassociative. -/
@[reassoc]
theorem coactLeft_coactLeft : coactLeft M ≫ Δ[A] ▷ M.X ≫ (α_ A A M.X).hom =
    coactLeft M ≫ A ◁ coactLeft M := by
  have h : leftAct M ≫ coactLeft M = Δ[A] ▷ M.X ≫ (α_ A A M.X).hom ≫ A ◁ leftAct M := by
    rw [show leftAct M ≫ coactLeft M = contraction μ[A] (leftAct M) from
      act_coLeft (mul_leftAct M), contraction_eq, copairing_mul_left]
  have e : coactLeft M = (λ_ M.X).inv ≫ (η[A] ≫ Δ[A]) ▷ M.X ≫ (α_ A A M.X).hom ≫
      A ◁ leftAct M := rfl
  symm
  calc
    coactLeft M ≫ A ◁ coactLeft M = (λ_ M.X).inv ≫ (η[A] ≫ Δ[A]) ▷ M.X ≫ (α_ A A M.X).hom ≫
        A ◁ (leftAct M ≫ coactLeft M) := by
      conv_lhs => arg 1; rw [e]
      simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A] ≫ A ◁ Δ[A]) ▷ M.X ⊗≫ A ◁ A ◁ leftAct M := by
      rw [h]; monoidal
    _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ M.X ⊗≫ (Δ[A] ▷ (A ⊗ M.X) ≫ (A ⊗ A) ◁ leftAct M) ⊗≫ 𝟙 _ := by
      rw [ComonObj.comul_assoc]; monoidal
    _ = _ := by
      rw [← whisker_exchange, e]; monoidal

omit [IsCommMonObj A] in
/-- The form of `A` closes the right coaction to the right action. -/
@[reassoc]
theorem coactRight_form :
    coactRight M ▷ A ≫ (α_ M.X A A).hom ≫ M.X ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ M.X).hom = M.act := by
  have h : coactRight M ≫ M.X ◁ ε[A] ≫ (ρ_ M.X).hom = 𝟙 M.X := by
    simp only [coactRight, coRight, Category.assoc]
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
    calc
      _ = (ρ_ M.X).inv ≫ M.X ◁ (η[A] ≫ Δ[A] ≫ A ◁ ε[A] ≫ (ρ_ A).hom) ≫ M.act := by monoidal
      _ = 𝟙 M.X := by
        rw [ComonObj.comul_counit_assoc, Iso.inv_hom_id, Category.comp_id, M.act_one,
          Iso.inv_hom_id]
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← act_coactRight_assoc, h, Category.comp_id]

/-- The form of `A` closes the left coaction to the left action. -/
@[reassoc]
theorem coactLeft_form :
    A ◁ coactLeft M ≫ (α_ A A M.X).inv ≫ (μ[A] ≫ ε[A]) ▷ M.X ≫ (λ_ M.X).hom = leftAct M := by
  have h : coactLeft M ≫ ε[A] ▷ M.X ≫ (λ_ M.X).hom = 𝟙 M.X := by
    simp only [coactLeft, coLeft, Category.assoc]
    rw [whisker_exchange_assoc, leftUnitor_naturality]
    calc
      _ = (λ_ M.X).inv ≫ (η[A] ≫ Δ[A] ≫ ε[A] ▷ A ≫ (λ_ A).hom) ▷ M.X ≫ leftAct M := by monoidal
      _ = 𝟙 M.X := by
        rw [ComonObj.counit_comul_assoc, Iso.inv_hom_id, Category.comp_id, one_leftAct,
          Iso.inv_hom_id]
  rw [comp_whiskerRight_assoc, ← leftAct_coactLeft_assoc, h, Category.comp_id]

omit [IsCommMonObj A] in
/-- The copairing passes an object, over it or under it. -/
theorem copairing_crossLeftwards (ov : Bool) (X : C) :
    (ρ_ X).inv ≫ X ◁ (η[A] ≫ Δ[A]) ≫ (α_ X A A).inv ≫ (crossLeftwards ov A X).hom ▷ A ≫
        (α_ A X A).hom ≫ A ◁ (crossLeftwards ov A X).hom =
      (λ_ X).inv ≫ (η[A] ≫ Δ[A]) ▷ X ≫ (α_ A A X).hom := by
  have hn : (ρ_ X).inv ≫ X ◁ (η[A] ≫ Δ[A]) ≫ (crossLeftwards ov (A ⊗ A) X).hom =
      (λ_ X).inv ≫ (η[A] ≫ Δ[A]) ▷ X := by
    rw [BraidedCategory.crossLeftwards_naturality, BraidedCategory.crossLeftwards_unit]
    simp
  rw [BraidedCategory.crossLeftwards_tensor] at hn
  rw [← Category.assoc, ← cancel_mono (α_ A A X).inv]
  simpa using hn

/-- Either braiding carries the right coaction to the left one. -/
@[reassoc]
theorem coactRight_crossLeftwards (ov : Bool) :
    coactRight M ≫ (crossLeftwards ov A M.X).hom = coactLeft M := by
  have hn : M.act ▷ A ≫ (crossLeftwards ov A M.X).hom = (α_ M.X A A).hom ≫
      M.X ◁ (crossLeftwards ov A A).hom ≫ (α_ M.X A A).inv ≫ (crossLeftwards ov A M.X).hom ▷ A ≫
        (α_ A M.X A).hom ≫ A ◁ M.act := by
    cases ov <;> simp [crossLeftwards]
  have hc : (η[A] ≫ Δ[A]) ≫ (crossLeftwards ov A A).hom = η[A] ≫ Δ[A] := by
    cases ov
    · exact copairing_braiding
    · change (η[A] ≫ Δ[A]) ≫ (β_ A A).inv = _
      rw [Category.assoc, comul_braiding_inv]
  have e := crossLeftwards_leftAct M ov
  rw [coactRight, coRight, coactLeft, coLeft, ← reassoc_of% copairing_crossLeftwards ov M.X]
  simp only [Category.assoc]
  rw [hn, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hc,
    ← MonoidalCategory.whiskerLeft_comp, e]

/-- A factor may pass the module in the coaction. -/
@[reassoc]
theorem act_coactLeft_first (ov : Bool) : M.act ≫ coactLeft M =
    coactLeft M ▷ A ≫ (α_ A M.X A).hom ≫ A ◁ (crossLeftwards ov A M.X).hom ≫ (α_ A A M.X).inv ≫
      μ[A] ▷ M.X := by
  rw [← coactRight_crossLeftwards M ov, act_coactRight_assoc, crossLeftwards_naturality,
    crossLeftwards_tensor]
  simp only [comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]

end FurtherNotions.CommutativeDatum
