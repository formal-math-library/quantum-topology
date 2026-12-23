/-
The coupons of the feet of 1-handles, with strands below and above.
-/
import Canon.Lemmas.FurtherNotions.KirbyHandles.FeetAlgebra
import Canon.Lemmas.FurtherNotions.KirbyHandles.Hooks
import Canon.Lemmas.FurtherNotions.KirbyPlug.Used
import Canon.RibbonGraph.Graph

/-!
# Coupons of feet

In the picture of a link that runs over 1-handles, the foot of a handle is a coupon with strands at
its bottom and at its top.  A morphism at the strands of the first foot may be moved through the
handle to the strands of the second one, where it appears upside down.

## Main definitions

* `FurtherNotions.KirbyPlug.firstPlug`, `FurtherNotions.KirbyPlug.secondPlug`: the coupons of the feet of a
  handle.
* `FurtherNotions.KirbyPlug.KirbyFeet`: Kirby tangles with the feet of `N` handles.
* `FurtherNotions.KirbyPlug.plug`: the coupon of a foot, with `m` strands below and `n` strands above.

## Main results

* `FurtherNotions.KirbyPlug.plug_exchange`: tangles are moved through a handle.
* `FurtherNotions.KirbyPlug.plug_tensorHom_plug`: two coupons side by side, with the handle put in.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat RibbonGraphB

universe v u

noncomputable section

namespace FurtherNotions.KirbyPlug

section Pairing

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- Morphisms from the unit at the inner ends of two objects are one morphism between them. -/
theorem whiskerLeft_tensorHom_whiskerRight {P Q A B A' B' : C} (x : 𝟙_ C ⟶ P) (y : 𝟙_ C ⟶ Q)
    (r : A ⊗ P ⟶ B) (s : Q ⊗ A' ⟶ B') :
    ((ρ_ A).inv ≫ A ◁ x ≫ r) ⊗ₘ ((λ_ A').inv ≫ y ▷ A' ≫ s) =
      A ◁ ((λ_ A').inv ≫ ((λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y)) ▷ A' ≫ (α_ P Q A').hom) ≫
        (α_ A P (Q ⊗ A')).inv ≫ (r ⊗ₘ s) := by
  monoidal

/-- A morphism at a foot on the right may be moved from the strands to the foot. -/
theorem comp_whiskerLeft_comp {P P' A A' B B' : C} {a : A' ⟶ A} {b : B ⟶ B'} (x : 𝟙_ C ⟶ P)
    {r : A ⊗ P ⟶ B} {p : P ⟶ P'} {r' : A' ⊗ P' ⟶ B'} (h : a ▷ P ≫ r ≫ b = A' ◁ p ≫ r') :
    a ≫ ((ρ_ A).inv ≫ A ◁ x ≫ r) ≫ b = (ρ_ A').inv ≫ A' ◁ (x ≫ p) ≫ r' := by
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← h, whisker_exchange_assoc]
  simp

/-- A morphism at a foot on the left may be moved from the strands to the foot. -/
theorem comp_whiskerRight_comp {Q Q' A A' B B' : C} {a : A' ⟶ A} {b : B ⟶ B'} (y : 𝟙_ C ⟶ Q)
    {s : Q ⊗ A ⟶ B} {q : Q ⟶ Q'} {s' : Q' ⊗ A' ⟶ B'} (h : Q ◁ a ≫ s ≫ b = q ▷ A' ≫ s') :
    a ≫ ((λ_ A).inv ≫ y ▷ A ≫ s) ≫ b = (λ_ A').inv ≫ (y ≫ q) ▷ A' ≫ s' := by
  simp only [MonoidalCategory.comp_whiskerRight, Category.assoc, ← h, ← whisker_exchange_assoc]
  simp

variable [RightRigidCategory C] (A B : C) {A' B' : C}

/-- The nested coevaluations of two objects. -/
def nestedCup : 𝟙_ C ⟶ (A ⊗ B) ⊗ (Bᘁ ⊗ Aᘁ) :=
  η_ A Aᘁ ≫ A ◁ ((λ_ Aᘁ).inv ≫ η_ B Bᘁ ▷ Aᘁ ≫ (α_ B Bᘁ Aᘁ).hom) ≫ (α_ A B (Bᘁ ⊗ Aᘁ)).inv

/-- The comparison of the dual of a tensor product with the tensor product of the duals. -/
def dualTensor : (A ⊗ B)ᘁ ⟶ Bᘁ ⊗ Aᘁ :=
  (ρ_ (A ⊗ B)ᘁ).inv ≫ (tensorLeftHomEquiv (𝟙_ C) (A ⊗ B) (A ⊗ B)ᘁ (Bᘁ ⊗ Aᘁ)).symm (nestedCup A B)

/-- The minimum of a tensor product is the nested minima of its factors. -/
@[reassoc]
theorem coevaluation_comp_dualTensor :
    η_ (A ⊗ B) (A ⊗ B)ᘁ ≫ (A ⊗ B) ◁ dualTensor A B = nestedCup A B := by
  apply (tensorLeftHomEquiv (𝟙_ C) (A ⊗ B) (A ⊗ B)ᘁ (Bᘁ ⊗ Aᘁ)).symm.injective
  rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, dualTensor, Iso.hom_inv_id_assoc]

variable {A B}

/-- Morphisms pass over nested minima, where they appear upside down and in the other order. -/
theorem nestedCup_comp (f : A ⟶ A') (g : B ⟶ B') : nestedCup A B ≫ (f ⊗ₘ g) ▷ (Bᘁ ⊗ Aᘁ) =
    nestedCup A' B' ≫ (A' ⊗ B') ◁ (rightAdjointMate g ⊗ₘ rightAdjointMate f) := by
  calc _ = η_ A Aᘁ ≫ (A ◁ ((λ_ Aᘁ).inv ≫ (η_ B Bᘁ ≫ g ▷ Bᘁ) ▷ Aᘁ ≫ (α_ B' Bᘁ Aᘁ).hom) ≫
        f ▷ (B' ⊗ Bᘁ ⊗ Aᘁ)) ≫ (α_ A' B' (Bᘁ ⊗ Aᘁ)).inv := by
        rw [nestedCup, tensorHom_def']
        monoidal
    _ = η_ A' A'ᘁ ≫ A' ◁ ((λ_ A'ᘁ).inv ≫ (𝟙_ C ◁ rightAdjointMate f ≫
          (η_ B' B'ᘁ ≫ B' ◁ rightAdjointMate g) ▷ Aᘁ) ≫ (α_ B' Bᘁ Aᘁ).hom) ≫
            (α_ A' B' (Bᘁ ⊗ Aᘁ)).inv := by
        rw [whisker_exchange, Category.assoc, ← coevaluation_comp_rightAdjointMate_assoc,
          coevaluation_comp_rightAdjointMate]
        monoidal
    _ = _ := by
        rw [whisker_exchange, nestedCup, tensorHom_def]
        monoidal

/-- The dual of a tensor product of morphisms is that of their duals in the other order. -/
theorem rightAdjointMate_comp_dualTensor (f : A ⟶ A') (g : B ⟶ B') :
    rightAdjointMate (f ⊗ₘ g) ≫ dualTensor A B =
      dualTensor A' B' ≫ (rightAdjointMate g ⊗ₘ rightAdjointMate f) := by
  apply KirbyHandles.Feet.eq_of_coevaluation (L := A' ⊗ B')
  simp only [MonoidalCategory.whiskerLeft_comp]
  rw [← Category.assoc, coevaluation_comp_rightAdjointMate, Category.assoc, ← whisker_exchange,
    coevaluation_comp_dualTensor_assoc, coevaluation_comp_dualTensor_assoc, nestedCup_comp]

end Pairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : TensorCat.IsRibbon θ} {R : Rings θ} {N : ℕ}
  (j : Fin N) (A B : C) {A' B' : C}

open Enlargement

/-- The coupon of the first foot of the handle `j`, with the strands `Aᘁ` at the bottom and `B` at
the top. -/
def firstPlug : (⟨Aᘁ⟩ : (handles hθ R N).Obj) ⟶ ⟨B⟩ :=
  (ρ_ _).inv ≫ _ ◁ firstFoot (A ⊗ B) j ≫
    incl (X := ⟨Aᘁ ⊗ (A ⊗ B)⟩) (Y := ⟨B⟩) ((α_ Aᘁ A B).inv ≫ ε_ A Aᘁ ▷ B ≫ (λ_ B).hom)

/-- The coupon of the second foot of the handle `j`, when the coupon of the first one has the
strands `Aᘁ` at the bottom and `B` at the top. -/
def secondPlug : (⟨A⟩ : (handles hθ R N).Obj) ⟶ ⟨Bᘁ⟩ :=
  (λ_ _).inv ≫ (secondFoot (A ⊗ B) j ≫ incl (Y := ⟨Bᘁ ⊗ Aᘁ⟩) (dualTensor A B)) ▷ _ ≫
    incl (X := ⟨(Bᘁ ⊗ Aᘁ) ⊗ A⟩) (Y := ⟨Bᘁ⟩) ((α_ Bᘁ Aᘁ A).hom ≫ Bᘁ ◁ ε_ A Aᘁ ≫ (ρ_ Bᘁ).hom)

variable {A B}

omit [BraidedCategory C] in
/-- Morphisms at the coupon of the first foot pass the maximum on its left. -/
theorem whiskerRight_evaluation (f : A ⟶ A') (g : B ⟶ B') :
    rightAdjointMate f ▷ (A ⊗ B) ≫ ((α_ Aᘁ A B).inv ≫ ε_ A Aᘁ ▷ B ≫ (λ_ B).hom) ≫ g =
      A'ᘁ ◁ (f ⊗ₘ g) ≫ (α_ A'ᘁ A' B').inv ≫ ε_ A' A'ᘁ ▷ B' ≫ (λ_ B').hom := by
  calc _ = (α_ A'ᘁ A B).inv ≫ (rightAdjointMate f ▷ A ≫ ε_ A Aᘁ) ▷ B ≫ 𝟙_ C ◁ g ≫ (λ_ B').hom := by
        monoidal
    _ = A'ᘁ ◁ f ▷ B ≫ (α_ A'ᘁ A' B).inv ≫ ((A'ᘁ ⊗ A') ◁ g ≫ ε_ A' A'ᘁ ▷ B') ≫ (λ_ B').hom := by
        rw [rightAdjointMate_comp_evaluation, whisker_exchange]
        monoidal
    _ = _ := by
        rw [tensorHom_def]
        monoidal

omit [BraidedCategory C] in
/-- Morphisms at the coupon of the second foot pass the maximum on its right. -/
theorem whiskerLeft_evaluation (f : A ⟶ A') (g : B ⟶ B') :
    (B'ᘁ ⊗ A'ᘁ) ◁ f ≫ ((α_ B'ᘁ A'ᘁ A').hom ≫ B'ᘁ ◁ ε_ A' A'ᘁ ≫ (ρ_ B'ᘁ).hom) ≫
        rightAdjointMate g =
      (rightAdjointMate g ⊗ₘ rightAdjointMate f) ▷ A ≫ (α_ Bᘁ Aᘁ A).hom ≫ Bᘁ ◁ ε_ A Aᘁ ≫
        (ρ_ Bᘁ).hom := by
  calc _ = (α_ B'ᘁ A'ᘁ A).hom ≫ B'ᘁ ◁ (A'ᘁ ◁ f ≫ ε_ A' A'ᘁ) ≫ rightAdjointMate g ▷ 𝟙_ C ≫
        (ρ_ Bᘁ).hom := by
        monoidal
    _ = (B'ᘁ ◁ rightAdjointMate f) ▷ A ≫ (α_ B'ᘁ Aᘁ A).hom ≫ (rightAdjointMate g ▷ (Aᘁ ⊗ A) ≫
        Bᘁ ◁ ε_ A Aᘁ) ≫ (ρ_ Bᘁ).hom := by
        rw [← rightAdjointMate_comp_evaluation, ← whisker_exchange]
        monoidal
    _ = _ := by
        rw [tensorHom_def']
        monoidal

/-- **Morphisms are moved through a handle**: from the strands of the first foot to those of the
second one. -/
theorem firstPlug_tensorHom_secondPlug (f : A ⟶ A') (g : B ⟶ B') :
    ((incl (rightAdjointMate f) : (⟨A'ᘁ⟩ : (handles hθ R N).Obj) ⟶ ⟨Aᘁ⟩) ≫ firstPlug j A B ≫
      (incl g : (⟨B⟩ : (handles hθ R N).Obj) ⟶ ⟨B'⟩)) ⊗ₘ secondPlug j A B =
        firstPlug j A' B' ⊗ₘ ((incl f : (⟨A⟩ : (handles hθ R N).Obj) ⟶ ⟨A'⟩) ≫ secondPlug j A' B' ≫
          (incl (rightAdjointMate g) : (⟨B'ᘁ⟩ : (handles hθ R N).Obj) ⟶ ⟨Bᘁ⟩)) := by
  have h₁ := comp_whiskerLeft_comp (C := (handles hθ R N).Obj) (firstFoot (A ⊗ B) j)
    (a := (incl (rightAdjointMate f) : ⟨A'ᘁ⟩ ⟶ ⟨Aᘁ⟩)) (b := (incl g : ⟨B⟩ ⟶ ⟨B'⟩))
    (r := incl (X := ⟨Aᘁ ⊗ (A ⊗ B)⟩) (Y := ⟨B⟩) ((α_ Aᘁ A B).inv ≫ ε_ A Aᘁ ▷ B ≫ (λ_ B).hom))
    (p := incl (f ⊗ₘ g)) (r' := incl (X := ⟨A'ᘁ ⊗ (A' ⊗ B')⟩) (Y := ⟨B'⟩)
      ((α_ A'ᘁ A' B').inv ≫ ε_ A' A'ᘁ ▷ B' ≫ (λ_ B').hom)) (by
        rw [incl_whiskerRight, whiskerLeft_incl]
        erw [incl_comp, incl_comp, incl_comp]
        exact congrArg incl (whiskerRight_evaluation f g))
  have h₂ := comp_whiskerRight_comp (C := (handles hθ R N).Obj)
    (secondFoot (A' ⊗ B') j ≫ incl (Y := ⟨B'ᘁ ⊗ A'ᘁ⟩) (dualTensor A' B'))
    (a := (incl f : ⟨A⟩ ⟶ ⟨A'⟩)) (b := (incl (rightAdjointMate g) : ⟨B'ᘁ⟩ ⟶ ⟨Bᘁ⟩))
    (s := incl (X := ⟨(B'ᘁ ⊗ A'ᘁ) ⊗ A'⟩) (Y := ⟨B'ᘁ⟩)
      ((α_ B'ᘁ A'ᘁ A').hom ≫ B'ᘁ ◁ ε_ A' A'ᘁ ≫ (ρ_ B'ᘁ).hom))
    (q := incl (rightAdjointMate g ⊗ₘ rightAdjointMate f))
    (s' := incl (X := ⟨(Bᘁ ⊗ Aᘁ) ⊗ A⟩) (Y := ⟨Bᘁ⟩)
      ((α_ Bᘁ Aᘁ A).hom ≫ Bᘁ ◁ ε_ A Aᘁ ≫ (ρ_ Bᘁ).hom)) (by
        rw [incl_whiskerRight, whiskerLeft_incl]
        erw [incl_comp, incl_comp, incl_comp]
        exact congrArg incl (whiskerLeft_evaluation f g))
  have key := congrArg (· ≫ (𝟙 (⟨A' ⊗ B'⟩ : (handles hθ R N).Obj) ⊗ₘ
    incl (Y := ⟨Bᘁ ⊗ Aᘁ⟩) (dualTensor A B))) (firstFoot_comp_tensorHom j (f ⊗ₘ g))
  simp only [tensorHom_comp_tensorHom, Category.comp_id, Category.assoc] at key
  erw [incl_comp] at key
  rw [rightAdjointMate_comp_dualTensor, ← incl_comp] at key
  refine (congrArg₂ (fun a b => a ⊗ₘ b) h₁ rfl).trans
    ((whiskerLeft_tensorHom_whiskerRight _ _ _ _).trans (Eq.trans ?_
      ((whiskerLeft_tensorHom_whiskerRight _ _ _ _).symm.trans
        (congrArg₂ (fun a b => a ⊗ₘ b) rfl h₂.symm))))
  rw [key]
  simp only [Category.assoc]

variable (R A B) in
/-- The strands below and above two coupons of feet that stand side by side turn back through one
ring. -/
def claspHom : Aᘁ ⊗ A ⟶ B ⊗ Bᘁ :=
  Aᘁ ◁ ((ρ_ A).inv ≫ A ◁ η_ B Bᘁ ≫ (α_ A B Bᘁ).inv ≫ R.ring (A ⊗ B) ▷ Bᘁ ≫ (α_ A B Bᘁ).hom) ≫
    (α_ Aᘁ A (B ⊗ Bᘁ)).inv ≫ ε_ A Aᘁ ▷ (B ⊗ Bᘁ) ≫ (λ_ (B ⊗ Bᘁ)).hom

omit [BraidedCategory C] in
/-- Nested minima and a maximum straighten the strands `A` and leave a minimum of `B`. -/
theorem nestedCup_evaluation : (λ_ A).inv ≫ nestedCup A B ▷ A ≫ (α_ (A ⊗ B) (Bᘁ ⊗ Aᘁ) A).hom ≫
    (A ⊗ B) ◁ ((α_ Bᘁ Aᘁ A).hom ≫ Bᘁ ◁ ε_ A Aᘁ ≫ (ρ_ Bᘁ).hom) =
      (ρ_ A).inv ≫ A ◁ η_ B Bᘁ ≫ (α_ A B Bᘁ).inv := by
  calc _ = 𝟙 _ ⊗≫ η_ A Aᘁ ▷ A ⊗≫ A ◁ (η_ B Bᘁ ▷ (Aᘁ ⊗ A) ≫ (B ⊗ Bᘁ) ◁ ε_ A Aᘁ) ⊗≫ 𝟙 _ := by
        rw [nestedCup]
        monoidal
    _ = 𝟙 _ ⊗≫ (η_ A Aᘁ ▷ A ⊗≫ A ◁ ε_ A Aᘁ) ⊗≫ A ◁ η_ B Bᘁ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ExactPairing.evaluation_coevaluation'']
        monoidal

omit [BraidedCategory C] in
/-- A morphism in nested minima between the two coupons of the feet, with the strands straightened.
-/
theorem claspHom_eq {c : A ⊗ B ⟶ A ⊗ B} :
    Aᘁ ◁ ((λ_ A).inv ≫ (nestedCup A B ≫ c ▷ (Bᘁ ⊗ Aᘁ)) ▷ A ≫
      (α_ (A ⊗ B) (Bᘁ ⊗ Aᘁ) A).hom) ≫ (α_ Aᘁ (A ⊗ B) ((Bᘁ ⊗ Aᘁ) ⊗ A)).inv ≫
        (((α_ Aᘁ A B).inv ≫ ε_ A Aᘁ ▷ B ≫ (λ_ B).hom) ⊗ₘ
          ((α_ Bᘁ Aᘁ A).hom ≫ Bᘁ ◁ ε_ A Aᘁ ≫ (ρ_ Bᘁ).hom)) =
      Aᘁ ◁ ((ρ_ A).inv ≫ A ◁ η_ B Bᘁ ≫ (α_ A B Bᘁ).inv ≫ c ▷ Bᘁ ≫ (α_ A B Bᘁ).hom) ≫
        (α_ Aᘁ A (B ⊗ Bᘁ)).inv ≫ ε_ A Aᘁ ▷ (B ⊗ Bᘁ) ≫ (λ_ (B ⊗ Bᘁ)).hom := by
  calc _ = Aᘁ ◁ ((λ_ A).inv ≫ nestedCup A B ▷ A ≫ (α_ (A ⊗ B) (Bᘁ ⊗ Aᘁ) A).hom ≫
        (c ▷ ((Bᘁ ⊗ Aᘁ) ⊗ A) ≫ (A ⊗ B) ◁ ((α_ Bᘁ Aᘁ A).hom ≫ Bᘁ ◁ ε_ A Aᘁ ≫ (ρ_ Bᘁ).hom))) ≫
          (α_ Aᘁ (A ⊗ B) Bᘁ).inv ≫ ((α_ Aᘁ A B).inv ≫ ε_ A Aᘁ ▷ B ≫ (λ_ B).hom) ▷ Bᘁ := by
        rw [tensorHom_def']
        monoidal
    _ = _ := by
        rw [← whisker_exchange, reassoc_of% nestedCup_evaluation]
        monoidal

/-- **The coupons of the two feet side by side**, with the handle put in. -/
theorem firstPlug_tensorHom_secondPlug_eq_used :
    (firstPlug j A B : (⟨Aᘁ⟩ : (handles hθ R N).Obj) ⟶ ⟨B⟩) ⊗ₘ secondPlug j A B =
      used {j} (claspHom R A B) := by
  have h : (λ_ (𝟙_ (handles hθ R N).Obj)).inv ≫ (firstFoot (A ⊗ B) j ⊗ₘ
      (secondFoot (A ⊗ B) j ≫ incl (Y := ⟨Bᘁ ⊗ Aᘁ⟩) (dualTensor A B))) =
        used (Y := ⟨(A ⊗ B) ⊗ (Bᘁ ⊗ Aᘁ)⟩) {j}
          (nestedCup A B ≫ R.ring (A ⊗ B) ▷ (Bᘁ ⊗ Aᘁ)) := by
    have h := congrArg (· ≫ (⟨A ⊗ B⟩ : (handles hθ R N).Obj) ◁ incl (Y := ⟨Bᘁ ⊗ Aᘁ⟩)
      (dualTensor A B)) (firstFoot_tensorHom_secondFoot (hθ := hθ) (R := R) j (A ⊗ B))
    simp only [Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id] at h
    refine h.trans ?_
    rw [id_tensorHom, whiskerLeft_incl]
    refine (used_comp_incl (Y := ⟨(A ⊗ B) ⊗ (A ⊗ B)ᘁ⟩) (Z := ⟨(A ⊗ B) ⊗ (Bᘁ ⊗ Aᘁ)⟩) _ _ _).trans ?_
    rw [Category.assoc, ← whisker_exchange, coevaluation_comp_dualTensor_assoc]
  refine (whiskerLeft_tensorHom_whiskerRight _ _ _ _).trans ?_
  rw [h, incl_tensorHom, used_whiskerRight]
  erw [used_comp_incl, incl_comp_used, whiskerLeft_used, incl_comp, used_comp_incl]
  exact congrArg (used {j}) claspHom_eq

section Kirby

attribute [local instance] KirbyValue.rightRigidCategory

/-- Linear combinations of Kirby tangles with the feet of `N` handles. -/
abbrev KirbyFeet (N : ℕ) : Type 1 :=
  (handles KirbyValue.isRibbon_twist kirbyRings N).Obj

/-- `n` strands. -/
def strands (n : ℕ) : KirbyFeet N := ⟨KirbyTangleCat.mk n⟩

/-- A bundle of `n` strands is a tensor product of `n` single strands. -/
theorem tensorList_replicate (n : ℕ) :
    tensorList (List.replicate n (strands 1 : KirbyFeet N)) = strands n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      change strands 1 ⊗ tensorList (List.replicate (n + 1) (strands 1)) = _
      rw [ih]
      exact congrArg strands (Nat.add_comm 1 (n + 1))

/-- **The coupon of a foot** of the handle `j`, with `m` strands at the bottom and `n` strands at
the top: all strands run through the handle. -/
def plug : ∀ (_ : Bool) (m n : ℕ), (strands m : KirbyFeet N) ⟶ strands n
  | false, m, n => firstPlug j (KirbyTangleCat.mk m) (KirbyTangleCat.mk n)
  | true, m, n => secondPlug j (KirbyTangleCat.mk m) (KirbyTangleCat.mk n)

/-- **Kirby tangles are moved through a handle**, from the strands of the first foot to those of the
second one. -/
theorem plug_exchange {m n m' n' : ℕ} (f : KirbyTangleCat.mk m ⟶ KirbyTangleCat.mk m')
    (g : KirbyTangleCat.mk n ⟶ KirbyTangleCat.mk n') :
    ((incl (rightAdjointMate f) : (strands m' : KirbyFeet N) ⟶ strands m) ≫ plug j false m n ≫
      (incl g : (strands n : KirbyFeet N) ⟶ strands n')) ⊗ₘ plug j true m n =
        plug j false m' n' ⊗ₘ ((incl f : (strands m : KirbyFeet N) ⟶ strands m') ≫
          plug j true m' n' ≫
            (incl (rightAdjointMate g) : (strands n' : KirbyFeet N) ⟶ strands n)) :=
  firstPlug_tensorHom_secondPlug j f g

/-- For the rings of Kirby tangles this is the clasp of two bundles in one dotted unknot. -/
theorem claspHom_kirbyRings (A B : KirbyTangleCat) :
    claspHom kirbyRings A B = KirbyHandles.clasp A B := by
  have h₁ : η_ B Bᘁ = cupAt B := bundlePairing_coevaluation B
  have h₂ : ε_ A Aᘁ = capAt A := bundlePairing_evaluation A
  rw [claspHom, h₁, h₂]
  rfl

/-- The coupons of the two feet of a handle side by side, with the handle put in: the strands below
and above turn back through one dotted unknot. -/
theorem plug_tensorHom_plug (m n : ℕ) :
    (plug j false m n : (strands m : KirbyFeet N) ⟶ strands n) ⊗ₘ plug j true m n =
      used {j} (KirbyHandles.clasp (KirbyTangleCat.mk m) (KirbyTangleCat.mk n)) := by
  rw [← claspHom_kirbyRings]
  exact firstPlug_tensorHom_secondPlug_eq_used j

end Kirby

end FurtherNotions.KirbyPlug

end
