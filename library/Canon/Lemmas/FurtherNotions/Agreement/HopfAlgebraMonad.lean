/-
The bimonad of a Hopf algebra in a braided category has invertible fusion operators.
-/
import Canon.CategoryTheory.Monad.HopfMonad
import Canon.Lemmas.Checks.HopfMonad.BraidedBialgebra
import Mathlib.CategoryTheory.Monoidal.Hopf_

/-!
# Hopf monads of Hopf algebras

The main examples of Bruguières and Virelizier are the endofunctors `A ⊗ ?` of a braided category,
for a Hopf algebra `A` whose antipode is invertible. Here their fusion operators are shown to be
invertible: up to exchanges of factors the left one is `a ⊗ b ↦ a₁ ⊗ a₂ b`, with the inverse
`a ⊗ b ↦ a₁ ⊗ S(a₂) b`, and the right one is the same map for the coproduct followed by the inverse
braiding, for which the inverse of `S` is an antipode.

## Main statements

* `FurtherNotions.HopfAlgebraMonad.isHopfMonad`: for a Hopf algebra `A` with invertible antipode in a
  braided category, `A ⊗ ?` is a Hopf monad.
-/

namespace FurtherNotions.HopfAlgebraMonad

universe v u

open CategoryTheory MonoidalCategory Checks.HopfMonad

open scoped MonObj ComonObj HopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Convolution

variable {A D M : C} [MonObj A] (c : D ⟶ D ⊗ D) (a : A ⊗ M ⟶ M)

/-- For a coproduct `c` on `D` and an action `a` of `A` on `M`, the map `d ⊗ m ↦ d₁ ⊗ f(d₂) m` of a
morphism `f : D ⟶ A`. -/
def convAct (f : D ⟶ A) : D ⊗ M ⟶ D ⊗ M :=
  c ▷ M ≫ (α_ D D M).hom ≫ D ◁ (f ▷ M ≫ a)

variable {c a}

/-- The map of a morphism followed by that of another is the map of their convolution. -/
theorem convAct_comp (hc : c ≫ c ▷ D ≫ (α_ D D D).hom = c ≫ D ◁ c)
    (ha : A ◁ a ≫ a = (α_ A A M).inv ≫ μ ▷ M ≫ a) (f g : D ⟶ A) :
    convAct c a f ≫ convAct c a g = convAct c a (c ≫ g ▷ D ≫ A ◁ f ≫ μ) := by
  have h : c ▷ M ≫ (α_ D D M).hom ≫ D ◁ (f ▷ M ≫ a) ≫ g ▷ M ≫ a =
      (c ≫ g ▷ D ≫ A ◁ f ≫ μ) ▷ M ≫ a := by
    rw [whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc, ha]
    simp
  have h' : c ▷ M ≫ (α_ D D M).hom ≫ c ▷ (D ⊗ M) ≫ (α_ D D (D ⊗ M)).hom =
      c ▷ M ≫ (α_ D D M).hom ≫ D ◁ (c ▷ M ≫ (α_ D D M).hom) := by
    have := congrArg (fun t => t ▷ M ≫ (α_ D (D ⊗ D) M).hom ≫ D ◁ (α_ D D M).hom) hc
    simp only [comp_whiskerRight, Category.assoc] at this
    simpa using this
  simp only [convAct, Category.assoc]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc, reassoc_of% h']
  simp only [← MonoidalCategory.whiskerLeft_comp, Category.assoc, h]

/-- The map of the unit of the convolution is the identity. -/
theorem convAct_one {e : D ⟶ 𝟙_ C} (he : c ≫ D ◁ e = (ρ_ D).inv)
    (ha : η ▷ M ≫ a = (λ_ M).hom) : convAct c a (e ≫ η) = 𝟙 (D ⊗ M) := by
  rw [convAct, comp_whiskerRight, Category.assoc, ha, MonoidalCategory.whiskerLeft_comp,
    ← associator_naturality_middle_assoc, ← comp_whiskerRight_assoc, he]
  simp

/-- The map of a morphism that is invertible for the convolution is invertible. -/
theorem isIso_convAct {e : D ⟶ 𝟙_ C} (hc : c ≫ c ▷ D ≫ (α_ D D D).hom = c ≫ D ◁ c)
    (he : c ≫ D ◁ e = (ρ_ D).inv) (ha : A ◁ a ≫ a = (α_ A A M).inv ≫ μ ▷ M ≫ a)
    (ha' : η ▷ M ≫ a = (λ_ M).hom) {f g : D ⟶ A} (h : c ≫ g ▷ D ≫ A ◁ f ≫ μ = e ≫ η)
    (h' : c ≫ f ▷ D ≫ A ◁ g ≫ μ = e ≫ η) : IsIso (convAct c a f) :=
  ⟨convAct c a g, by rw [convAct_comp hc ha, h, convAct_one he ha'],
    by rw [convAct_comp hc ha, h', convAct_one he ha']⟩

end Convolution

section FreeModule

variable (A : C) [MonObj A]

/-- The action of `A` on the free module `A ⊗ Z`. -/
def freeAct (Z : C) : A ⊗ (A ⊗ Z) ⟶ A ⊗ Z :=
  (α_ A A Z).inv ≫ μ ▷ Z

/-- The free module is a module: products act by the composite. -/
theorem freeAct_assoc (Z : C) : A ◁ freeAct A Z ≫ freeAct A Z =
    (α_ A A (A ⊗ Z)).inv ≫ μ ▷ (A ⊗ Z) ≫ freeAct A Z :=
  ((algebraMonad A).assoc Z).trans (Category.assoc _ _ _)

/-- The free module is a module: the unit acts by the identity. -/
theorem one_freeAct (Z : C) : η ▷ (A ⊗ Z) ≫ freeAct A Z = (λ_ (A ⊗ Z)).hom := by
  have h := (algebraMonad A).left_unit Z
  exact ((Iso.inv_comp_eq _).1 ((Category.assoc _ _ _).symm.trans h)).trans (Category.comp_id _)

/-- The action on the free module of a tensor product. -/
theorem freeAct_whiskerRight (X Y : C) :
    A ◁ (α_ A X Y).inv ≫ (α_ A (A ⊗ X) Y).inv ≫ freeAct A X ▷ Y =
      freeAct A (X ⊗ Y) ≫ (α_ A X Y).inv := by
  simp [freeAct]

/-- The action on the free module is natural. -/
@[reassoc]
theorem whiskerLeft_freeAct {X Y : C} (f : X ⟶ Y) :
    A ◁ A ◁ f ≫ freeAct A Y = freeAct A X ≫ A ◁ f :=
  (algebraMonad A).μ.naturality f

end FreeModule

variable [BraidedCategory C]

section Pass

/-- The exchange of `A` with the first factor of `X ⊗ Y`. -/
def pass (A X Y : C) : A ⊗ (X ⊗ Y) ⟶ X ⊗ (A ⊗ Y) :=
  (α_ A X Y).inv ≫ (β_ A X).hom ▷ Y ≫ (α_ X A Y).hom

/-- The exchange is invertible. -/
instance isIso_pass (A X Y : C) : IsIso (pass A X Y) := by
  rw [pass]
  infer_instance

/-- The exchange of the middle factors. -/
theorem tensorμ_eq_pass (A B X Y : C) :
    tensorμ A B X Y = (α_ A B (X ⊗ Y)).hom ≫ A ◁ pass B X Y ≫ (α_ A X (B ⊗ Y)).inv := by
  simp [tensorμ, pass]

/-- A tensor product is exchanged factor by factor. -/
theorem pass_tensor_left (A B X Y : C) : pass (A ⊗ B) X Y =
    (α_ A B (X ⊗ Y)).hom ≫ A ◁ pass B X Y ≫ pass A X (B ⊗ Y) ≫ X ◁ (α_ A B Y).inv := by
  simp only [pass, BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- An object is exchanged with a tensor product factor by factor. -/
theorem pass_tensor_right (A X Y Z : C) : pass A (X ⊗ Y) Z =
    A ◁ (α_ X Y Z).hom ≫ pass A X (Y ⊗ Z) ≫ X ◁ pass A Y Z ≫ (α_ X Y (A ⊗ Z)).inv := by
  simp only [pass, BraidedCategory.braiding_tensor_right_hom]
  monoidal

/-- The exchange is natural in the object that moves. -/
@[reassoc]
theorem whiskerRight_pass {A A' : C} (f : A ⟶ A') (X Y : C) :
    f ▷ (X ⊗ Y) ≫ pass A' X Y = pass A X Y ≫ X ◁ f ▷ Y := by
  simp only [pass, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_left, comp_whiskerRight_assoc,
    associator_naturality_middle]

/-- The exchange is natural in the object that is passed. -/
@[reassoc]
theorem whiskerLeft_whiskerRight_pass (A : C) {X X' : C} (f : X ⟶ X') (Y : C) :
    A ◁ (f ▷ Y) ≫ pass A X' Y = pass A X Y ≫ f ▷ (A ⊗ Y) := by
  simp only [pass, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left]

/-- The inverse braiding followed by the exchange. -/
@[reassoc]
theorem braiding_inv_whiskerRight_pass (A Z : C) :
    (β_ A A).inv ▷ Z ≫ (α_ A A Z).hom ≫ pass A A Z = (α_ A A Z).hom := by
  simp [pass]

end Pass

section Fusion

variable (A : C) [MonObj A]

/-- A product in `A` passes an object as its factors do. -/
@[reassoc]
theorem pass_pass_freeAct (X Y : C) : A ◁ pass A X Y ≫ pass A X (A ⊗ Y) ≫ X ◁ freeAct A Y =
    freeAct A (X ⊗ Y) ≫ pass A X Y := by
  rw [freeAct, freeAct, Category.assoc, whiskerRight_pass, pass_tensor_left]
  simp

/-- A product in `A` is passed as its factors are. -/
@[reassoc]
theorem freeAct_pass (Z : C) : A ◁ freeAct A Z ≫ pass A A Z =
    pass A A (A ⊗ Z) ≫ A ◁ pass A A Z ≫ freeAct A (A ⊗ Z) := by
  rw [freeAct, freeAct, MonoidalCategory.whiskerLeft_comp, Category.assoc,
    whiskerLeft_whiskerRight_pass, pass_tensor_right]
  simp

variable [ComonObj A]

/-- The left fusion operator, up to exchanges. -/
theorem pass_leftFusion (X Y : C) : A ◁ pass A X Y ≫ (algebraMonad A).leftFusion X Y =
    convAct Δ (freeAct A (X ⊗ Y)) (𝟙 A) ≫ A ◁ pass A X Y ≫ (α_ A X (A ⊗ Y)).inv := by
  change A ◁ pass A X Y ≫ (Δ ▷ (X ⊗ (A ⊗ Y)) ≫ tensorμ A A X (A ⊗ Y)) ≫
    (A ⊗ X) ◁ freeAct A Y = _
  simp only [tensorμ_eq_pass, convAct, Category.assoc, id_whiskerRight, Category.id_comp]
  rw [whisker_exchange_assoc, associator_naturality_right_assoc, ← associator_inv_naturality_right,
    ← MonoidalCategory.whiskerLeft_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, pass_pass_freeAct]

/-- The right fusion operator, up to exchanges. -/
theorem rightFusion_eq (X Y : C) : (algebraMonad A).rightFusion X Y =
    A ◁ (α_ A X Y).hom ≫ convAct (Δ ≫ (β_ A A).inv) (freeAct A (X ⊗ Y)) (𝟙 A) ≫
      pass A A (X ⊗ Y) ≫ A ◁ pass A X Y ≫ (α_ A X (A ⊗ Y)).inv := by
  change (Δ ▷ ((A ⊗ X) ⊗ Y) ≫ tensorμ A A (A ⊗ X) Y) ≫ freeAct A X ▷ (A ⊗ Y) = _
  simp only [tensorμ_eq_pass, convAct, Category.assoc, id_whiskerRight, Category.id_comp,
    freeAct_pass_assoc, comp_whiskerRight, braiding_inv_whiskerRight_pass_assoc,
    pass_tensor_right, MonoidalCategory.whiskerLeft_comp, freeAct_whiskerRight,
    whiskerLeft_freeAct_assoc]
  rw [← associator_naturality_right_assoc, ← whisker_exchange_assoc]

end Fusion

section Coopposite

variable (A : C)

/-- The coproduct followed by the inverse braiding is coassociative. -/
theorem comul_braiding_assoc [ComonObj A] :
    (Δ ≫ (β_ A A).inv) ≫ (Δ ≫ (β_ A A).inv) ▷ A ≫ (α_ A A A).hom =
      (Δ ≫ (β_ A A).inv) ≫ A ◁ (Δ ≫ (β_ A A).inv) := by
  have h := congrArg Iso.inv (BraidedCategory.yang_baxter_iso A A A)
  simp only [Iso.trans_inv, whiskerLeftIso_inv, whiskerRightIso_inv, Iso.symm_inv,
    Category.assoc] at h
  rw [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc,
    Category.assoc, ← BraidedCategory.braiding_inv_naturality_right_assoc,
    ← BraidedCategory.braiding_inv_naturality_left_assoc, ComonObj.comul_assoc_flip_assoc,
    BraidedCategory.braiding_tensor_left_inv, BraidedCategory.braiding_tensor_right_inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h]

/-- The counit is one for the coproduct followed by the inverse braiding. -/
theorem comul_braiding_counit [ComonObj A] : (Δ ≫ (β_ A A).inv) ≫ A ◁ ε = (ρ_ A).inv := by
  rw [Category.assoc, ← BraidedCategory.braiding_inv_naturality_left,
    ComonObj.counit_comul_assoc]
  simp

variable [HopfObj A] [IsIso 𝒮[A]]

/-- The inverse antipode is a left antipode for the coproduct followed by the inverse braiding. -/
theorem comul_braiding_inv_antipode_left :
    (Δ ≫ (β_ A A).inv) ≫ inv 𝒮[A] ▷ A ≫ A ◁ 𝟙 A ≫ μ = ε ≫ η := by
  rw [← cancel_mono 𝒮[A]]
  simp only [Category.assoc, HopfObj.mul_antipode]
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, IsIso.inv_hom_id, Category.id_comp, id_tensorHom,
    ← BraidedCategory.braiding_inv_naturality_left_assoc, Iso.inv_hom_id_assoc,
    HopfObj.antipode_left, HopfObj.one_antipode]

/-- The inverse antipode is a right antipode for the coproduct followed by the inverse braiding. -/
theorem comul_braiding_inv_antipode_right :
    (Δ ≫ (β_ A A).inv) ≫ 𝟙 A ▷ A ≫ A ◁ inv 𝒮[A] ≫ μ = ε ≫ η := by
  rw [← cancel_mono 𝒮[A]]
  simp only [Category.assoc, HopfObj.mul_antipode]
  rw [id_whiskerRight, Category.id_comp, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, IsIso.inv_hom_id, Category.id_comp, tensorHom_id,
    ← BraidedCategory.braiding_inv_naturality_right_assoc, Iso.inv_hom_id_assoc,
    HopfObj.antipode_right, HopfObj.one_antipode]

end Coopposite

/-- For a Hopf algebra `A` with invertible antipode in a braided category, `A ⊗ ?` is a bimonad
with invertible fusion operators. -/
theorem isHopfMonad (A : C) [HopfObj A] [IsIso 𝒮[A]] : (algebraMonad A).IsHopfMonad where
  toIsBimonad := (algebraMonad_isBimonad_iff A).2 ⟨inferInstance, rfl, rfl⟩
  isIso_leftFusion X Y := by
    have h₁ : IsIso (convAct Δ (freeAct A (X ⊗ Y)) (𝟙 A)) :=
      isIso_convAct (ComonObj.comul_assoc A).symm (ComonObj.comul_counit A) (freeAct_assoc A _)
        (one_freeAct A _) (g := 𝒮[A]) (by simp) (by simp)
    have h₂ : IsIso (A ◁ pass A X Y ≫ (α_ A X (A ⊗ Y)).inv) := inferInstance
    have h₃ : IsIso (A ◁ pass A X Y ≫ (algebraMonad A).leftFusion X Y) := by
      rw [pass_leftFusion]
      exact IsIso.comp_isIso' h₁ h₂
    exact IsIso.of_isIso_comp_left (A ◁ pass A X Y) ((algebraMonad A).leftFusion X Y)
  isIso_rightFusion X Y := by
    have h₁ : IsIso (convAct (Δ ≫ (β_ A A).inv) (freeAct A (X ⊗ Y)) (𝟙 A)) :=
      isIso_convAct (comul_braiding_assoc A) (comul_braiding_counit A) (freeAct_assoc A _)
        (one_freeAct A _) (comul_braiding_inv_antipode_left A)
        (comul_braiding_inv_antipode_right A)
    have h₂ : IsIso (A ◁ (α_ A X Y).hom) := inferInstance
    have h₃ : IsIso (pass A A (X ⊗ Y) ≫ A ◁ pass A X Y ≫ (α_ A X (A ⊗ Y)).inv) := inferInstance
    rw [rightFusion_eq]
    exact IsIso.comp_isIso' h₂ (IsIso.comp_isIso' h₁ h₃)

end FurtherNotions.HopfAlgebraMonad
