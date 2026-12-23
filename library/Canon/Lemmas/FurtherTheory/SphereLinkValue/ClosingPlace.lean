import Canon.Lemmas.FurtherTheory.SphereLinkValue.CutNumber
import Canon.Lemmas.Lyubashenko.ClosingPoint

/-!
# The place at which an arc is closed

A component that is cut at two places is closed at one of them by the coevaluation and at the other
one by a point of the coend. The two ways agree.

## Main definitions and results

* `FurtherTheory.twistedDual`: the left dual as a right dual, by the twist.
* `FurtherTheory.crossedLegs`: the colours of two nested arcs are brought to the coend.
* `FurtherTheory.exists_closings`: the two ways to close the arcs agree on points.
-/

universe v u

open Lyubashenko CategoryTheory MonoidalCategory

namespace FurtherTheory

section Crossed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {F : C}

/-- The second of four factors passes behind the others; the outer and the inner factors are then
joined to the object `F`. -/
noncomputable def crossedLegs {P Q R S : C} (j : P ⊗ S ⟶ F) (j' : R ⊗ Q ⟶ F) :
    P ⊗ (Q ⊗ (R ⊗ S)) ⟶ F ⊗ F :=
  𝟙 _ ⊗≫ P ◁ ((β_ Q R).hom ▷ S ≫ (β_ (R ⊗ Q) S).hom) ⊗≫ (j ⊗ₘ j')

/-- Morphisms in front of the four factors. -/
theorem comp_crossedLegs {P Q R S P' Q' R' S' : C} (a : P' ⟶ P) (b : Q' ⟶ Q) (c : R' ⟶ R)
    (d : S' ⟶ S) (j : P ⊗ S ⟶ F) (j' : R ⊗ Q ⟶ F) :
    (a ⊗ₘ (b ⊗ₘ (c ⊗ₘ d))) ≫ crossedLegs j j' =
      crossedLegs ((a ⊗ₘ d) ≫ j) ((c ⊗ₘ b) ≫ j') := by
  have h : ((b ⊗ₘ c) ⊗ₘ d) ≫ (β_ Q R).hom ▷ S ≫ (β_ (R ⊗ Q) S).hom =
      ((β_ Q' R').hom ▷ S' ≫ (β_ (R' ⊗ Q') S').hom) ≫ (d ⊗ₘ (c ⊗ₘ b)) := by
    have h₁ : ((b ⊗ₘ c) ⊗ₘ d) ≫ (β_ Q R).hom ▷ S = (β_ Q' R').hom ▷ S' ≫ ((c ⊗ₘ b) ⊗ₘ d) := by
      rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
        BraidedCategory.braiding_naturality, Category.id_comp, Category.comp_id]
    rw [reassoc_of% h₁, BraidedCategory.braiding_naturality, Category.assoc]
  calc _ = 𝟙 _ ⊗≫ a ▷ (Q' ⊗ R' ⊗ S') ⊗≫
          P ◁ (((b ⊗ₘ c) ⊗ₘ d) ≫ (β_ Q R).hom ▷ S ≫ (β_ (R ⊗ Q) S).hom) ⊗≫ (j ⊗ₘ j') := by
        simp only [crossedLegs, MonoidalCategory.tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (a ▷ ((Q' ⊗ R') ⊗ S') ≫ P ◁ ((β_ Q' R').hom ▷ S' ≫ (β_ (R' ⊗ Q') S').hom)) ⊗≫
          P ◁ (d ⊗ₘ (c ⊗ₘ b)) ⊗≫ (j ⊗ₘ j') := by
        rw [h]
        monoidal
    _ = 𝟙 _ ⊗≫ P' ◁ ((β_ Q' R').hom ▷ S' ≫ (β_ (R' ⊗ Q') S').hom) ⊗≫
          ((a ⊗ₘ d) ▷ (R' ⊗ Q') ≫ (P ⊗ S) ◁ (c ⊗ₘ b)) ⊗≫ (j ⊗ₘ j') := by
        rw [← whisker_exchange]
        simp only [MonoidalCategory.tensorHom_def]
        monoidal
    _ = _ := by
        have e : (((a ⊗ₘ d) ≫ j) ⊗ₘ ((c ⊗ₘ b) ≫ j')) =
            ((a ⊗ₘ d) ▷ (R' ⊗ Q') ≫ (P ⊗ S) ◁ (c ⊗ₘ b)) ≫ (j ⊗ₘ j') := by
          rw [← MonoidalCategory.tensorHom_def, tensorHom_comp_tensorHom]
        rw [crossedLegs, e]
        monoidal

end Crossed

attribute [local instance 1100] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  (θ : 𝟭 C ≅ 𝟭 C)

/-- The left dual is a right dual by the twist. -/
@[instance_reducible]
noncomputable def twistedDual (X : C) : ExactPairing X (ᘁX : C) :=
  @exactPairingCongrLeft C _ _ X ((ᘁX : C)ᘁ : C) (ᘁX : C)
    (TensorCat.twistedPairing θ (ᘁX : C)) (leftDualIso X)

/-- A morphism passes the evaluation of the left duals as right duals. -/
theorem leftAdjointMate_comp_twistedDual {A B : C} (f : A ⟶ B) :
    (ᘁf) ▷ A ≫ (twistedDual θ A).evaluation' = (ᘁB : C) ◁ f ≫ (twistedDual θ B).evaluation' := by
  have h := @Pivotal.leftMate_evaluation C _ _ (ᘁB : C) ((ᘁB : C)ᘁ : C) (ᘁA : C) ((ᘁA : C)ᘁ : C)
    (TensorCat.twistedPairing θ (ᘁB : C)) (TensorCat.twistedPairing θ (ᘁA : C)) (ᘁf)
  have h' : @Pivotal.leftMate C _ _ (ᘁB : C) ((ᘁB : C)ᘁ : C) (ᘁA : C) ((ᘁA : C)ᘁ : C)
    (TensorCat.twistedPairing θ (ᘁB : C)) (TensorCat.twistedPairing θ (ᘁA : C)) (ᘁf) =
      ((ᘁf)ᘁ) := (TensorCat.matesAgree_twistedPairing θ (ᘁf)).symm
  rw [h'] at h
  calc (ᘁf) ▷ A ≫ (ᘁA : C) ◁ (leftDualIso A).hom ≫
        (TensorCat.twistedPairing θ (ᘁA : C)).evaluation'
      = (ᘁB : C) ◁ (leftDualIso A).hom ≫ (ᘁf) ▷ ((ᘁA : C)ᘁ : C) ≫
        (TensorCat.twistedPairing θ (ᘁA : C)).evaluation' := by
        rw [whisker_exchange_assoc]
    _ = (ᘁB : C) ◁ ((leftDualIso A).hom ≫ (ᘁf)ᘁ) ≫
        (TensorCat.twistedPairing θ (ᘁB : C)).evaluation' := by
        rw [MonoidalCategory.whiskerLeft_comp_assoc]
        exact congrArg ((ᘁB : C) ◁ (leftDualIso A).hom ≫ ·) h.symm
    _ = _ := by
        rw [← comp_rightDualIso_hom, MonoidalCategory.whiskerLeft_comp_assoc]
        rfl

/-- The left duals as right duals. -/
@[instance_reducible]
noncomputable def twistedDuals : RightRigidCategory C where
  rightDual X := { rightDual := (ᘁX : C), exact := twistedDual θ X }

/-- The mates for the two dualities agree. -/
theorem rightAdjointMate_twistedDuals {A B : C} (f : A ⟶ B) :
    @rightAdjointMate C _ _ A B ((twistedDuals θ).rightDual A) ((twistedDuals θ).rightDual B) f =
      (ᘁf) := by
  refine @PivotalCategoryB.eq_of_whiskerRight_comp_evaluation_eq C _ _ (ᘁB : C) A (ᘁA : C)
    (twistedDual θ A) _ _ ?_
  exact (@rightAdjointMate_comp_evaluation C _ _ A B ((twistedDuals θ).rightDual A)
    ((twistedDuals θ).rightDual B) f).trans (leftAdjointMate_comp_twistedDual θ f).symm

/-- **The point at which an arc is closed** by an element of the coend can be moved. -/
theorem closing_exchange {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) {T : C}
    (k : ∀ U V : C, U ⊗ ((ᘁV : C) ⊗ (V ⊗ (ᘁU : C))) ⟶ T)
    (hU : ∀ ⦃A B : C⦄ (f : A ⟶ B) (V : C), f ▷ ((ᘁV : C) ⊗ (V ⊗ (ᘁB : C))) ≫ k B V =
      A ◁ (ᘁV : C) ◁ V ◁ (ᘁf) ≫ k A V)
    (hV : ∀ (U : C) ⦃A B : C⦄ (f : A ⟶ B), U ◁ (ᘁf) ▷ (A ⊗ (ᘁU : C)) ≫ k U A =
      U ◁ (ᘁB : C) ◁ f ▷ (ᘁU : C) ≫ k U B) (Λ : 𝟙_ C ⟶ F) {h₁ h₂ : F ⟶ T}
    (e₁ : ∀ X : C, i X ≫ h₁ =
      𝟙 _ ⊗≫ (X ⊗ (ᘁX : C)) ◁ (twistedDual θ X).coevaluation' ⊗≫ k X X)
    (e₂ : ∀ X : C, i X ≫ h₂ =
      𝟙 _ ⊗≫ (twistedDual θ X).coevaluation' ▷ (X ⊗ (ᘁX : C)) ⊗≫ k X X) :
    Λ ≫ h₁ = Λ ≫ h₂ := by
  refine @closingPoint C _ _ (twistedDuals θ) T k F i ?_ ?_ ?_ ?_ Λ h₁ h₂ e₁ e₂
  · intro Q Z g hg
    refine (hF.existsUnique_whiskerRight_comp Q (Qᘁ : C) g fun A B f => ?_).exists
    have := hg f
    rw [rightAdjointMate_twistedDuals] at this
    exact this
  · intro Q Z g h hgh
    exact hF.whiskerRight_hom_ext Q (Qᘁ : C) hgh
  · intro A B f V
    rw [rightAdjointMate_twistedDuals]
    exact hU f V
  · intro U A B f
    rw [rightAdjointMate_twistedDuals]
    exact hV U f

/-- A morphism passes the coevaluation of the left duals as right duals. -/
theorem twistedDual_coevaluation_comp {A B : C} (f : A ⟶ B) :
    (twistedDual θ B).coevaluation' ≫ B ◁ (ᘁf) =
      (twistedDual θ A).coevaluation' ≫ f ▷ (ᘁA : C) := by
  have h := @coevaluation_comp_rightAdjointMate C _ _ A B ((twistedDuals θ).rightDual A)
    ((twistedDuals θ).rightDual B) f
  rw [rightAdjointMate_twistedDuals] at h
  exact h

/-- **The two ways to close two nested arcs** agree on the points of the coend. -/
theorem exists_closings {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F) : ∃ h₁ h₂ : F ⟶ F ⊗ F,
      (∀ X : C, i X ≫ h₁ = 𝟙 _ ⊗≫ (X ⊗ (ᘁX : C)) ◁ (twistedDual θ X).coevaluation' ⊗≫
        crossedLegs (i X) (i X)) ∧
      (∀ X : C, i X ≫ h₂ = 𝟙 _ ⊗≫ (twistedDual θ X).coevaluation' ▷ (X ⊗ (ᘁX : C)) ⊗≫
        crossedLegs (i X) (i X)) ∧ Λ ≫ h₁ = Λ ≫ h₂ := by
  have hU : ∀ ⦃A B : C⦄ (f : A ⟶ B) (V : C), f ▷ ((ᘁV : C) ⊗ (V ⊗ (ᘁB : C))) ≫
      crossedLegs (i B) (i V) = A ◁ (ᘁV : C) ◁ V ◁ (ᘁf) ≫ crossedLegs (i A) (i V) := by
    intro A B f V
    have h₁ := comp_crossedLegs f (𝟙 (ᘁV : C)) (𝟙 V) (𝟙 (ᘁB : C)) (i B) (i V)
    have h₂ := comp_crossedLegs (𝟙 A) (𝟙 (ᘁV : C)) (𝟙 V) (ᘁf) (i A) (i V)
    simp only [id_tensorHom, tensorHom_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp] at h₁ h₂
    rw [h₁, h₂]
    exact congrArg (crossedLegs · (i V)) (hF.1 f)
  have hV : ∀ (U : C) ⦃A B : C⦄ (f : A ⟶ B), U ◁ (ᘁf) ▷ (A ⊗ (ᘁU : C)) ≫
      crossedLegs (i U) (i A) = U ◁ (ᘁB : C) ◁ f ▷ (ᘁU : C) ≫ crossedLegs (i U) (i B) := by
    intro U A B f
    have h₁ := comp_crossedLegs (𝟙 U) (ᘁf) (𝟙 A) (𝟙 (ᘁU : C)) (i U) (i A)
    have h₂ := comp_crossedLegs (𝟙 U) (𝟙 (ᘁB : C)) f (𝟙 (ᘁU : C)) (i U) (i B)
    simp only [id_tensorHom, tensorHom_id, MonoidalCategory.id_whiskerRight,
      Category.id_comp] at h₁ h₂
    rw [h₁, h₂]
    exact congrArg (crossedLegs (i U)) (hF.1 f).symm
  let k : ∀ U V : C, U ⊗ ((ᘁV : C) ⊗ (V ⊗ (ᘁU : C))) ⟶ F ⊗ F := fun U V =>
    crossedLegs (i U) (i V)
  let g₁ : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F ⊗ F := fun X =>
    𝟙 _ ⊗≫ (X ⊗ (ᘁX : C)) ◁ (twistedDual θ X).coevaluation' ⊗≫ k X X
  let g₂ : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F ⊗ F := fun X =>
    𝟙 _ ⊗≫ (twistedDual θ X).coevaluation' ▷ (X ⊗ (ᘁX : C)) ⊗≫ k X X
  have d₁ : ∀ ⦃A B : C⦄ (f : A ⟶ B), f ▷ (ᘁB : C) ≫ g₁ B = A ◁ (ᘁf) ≫ g₁ A := by
    intro A B f
    calc f ▷ (ᘁB : C) ≫ g₁ B
        = 𝟙 _ ⊗≫ (f ▷ (ᘁB : C) ▷ 𝟙_ C ≫ (B ⊗ (ᘁB : C)) ◁ (twistedDual θ B).coevaluation') ⊗≫
            k B B := by
          simp only [g₁]
          monoidal
      _ = 𝟙 _ ⊗≫ (A ⊗ (ᘁB : C)) ◁ (twistedDual θ B).coevaluation' ⊗≫
            (f ▷ ((ᘁB : C) ⊗ (B ⊗ (ᘁB : C))) ≫ k B B) := by
          rw [← whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (A ⊗ (ᘁB : C)) ◁ ((twistedDual θ B).coevaluation' ≫ B ◁ (ᘁf)) ⊗≫ k A B := by
          rw [hU]
          monoidal
      _ = 𝟙 _ ⊗≫ (A ⊗ (ᘁB : C)) ◁ (twistedDual θ A).coevaluation' ⊗≫
            (A ◁ (ᘁB : C) ◁ f ▷ (ᘁA : C) ≫ k A B) := by
          rw [twistedDual_coevaluation_comp]
          monoidal
      _ = 𝟙 _ ⊗≫ ((A ⊗ (ᘁB : C)) ◁ (twistedDual θ A).coevaluation' ≫
            (A ◁ (ᘁf)) ▷ (A ⊗ (ᘁA : C))) ⊗≫ k A A := by
          rw [← hV]
          monoidal
      _ = _ := by
          rw [whisker_exchange]
          simp only [g₁]
          monoidal
  have d₂ : ∀ ⦃A B : C⦄ (f : A ⟶ B), f ▷ (ᘁB : C) ≫ g₂ B = A ◁ (ᘁf) ≫ g₂ A := by
    intro A B f
    calc f ▷ (ᘁB : C) ≫ g₂ B
        = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ▷ (ᘁB : C) ≫ (twistedDual θ B).coevaluation' ▷ (B ⊗ (ᘁB : C))) ⊗≫
            k B B := by
          simp only [g₂]
          monoidal
      _ = 𝟙 _ ⊗≫ (twistedDual θ B).coevaluation' ▷ (A ⊗ (ᘁB : C)) ⊗≫
            (B ◁ (ᘁB : C) ◁ f ▷ (ᘁB : C) ≫ k B B) := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ ((twistedDual θ B).coevaluation' ≫ B ◁ leftAdjointMate f) ▷ (A ⊗ (ᘁB : C)) ⊗≫
            k B A := by
          rw [← hV]
          monoidal
      _ = 𝟙 _ ⊗≫ (twistedDual θ A).coevaluation' ▷ (A ⊗ (ᘁB : C)) ⊗≫
            (f ▷ ((ᘁA : C) ⊗ (A ⊗ (ᘁB : C))) ≫ k B A) := by
          rw [twistedDual_coevaluation_comp]
          monoidal
      _ = 𝟙 _ ⊗≫ ((twistedDual θ A).coevaluation' ▷ (A ⊗ (ᘁB : C)) ≫
            (A ⊗ (ᘁA : C)) ◁ (A ◁ (ᘁf))) ⊗≫ k A A := by
          rw [hU]
          monoidal
      _ = _ := by
          rw [← whisker_exchange]
          simp only [g₂]
          monoidal
  obtain ⟨h₁, e₁, -⟩ := hF.2 g₁ d₁
  obtain ⟨h₂, e₂, -⟩ := hF.2 g₂ d₂
  exact ⟨h₁, h₂, e₁, e₂, closing_exchange θ hF (fun U V => crossedLegs (i U) (i V)) hU hV Λ e₁ e₂⟩

end FurtherTheory
