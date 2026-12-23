/-
The monoidal category of modules over a bimonoid in a braided category.
-/
import Mathlib.CategoryTheory.Monoidal.Bimon_
import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Modules over a bimonoid

Let `B` be a bimonoid in a braided category.  The tensor product of two `B`-modules is a `B`-module
with the diagonal action `b · (x ⊗ y) = b₁ · x ⊗ b₂ · y`, and the `B`-modules form a monoidal
category.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.tensorAct`: the diagonal action.
* `FurtherTheorems.EtingofKazhdan.trivial`: an object with the trivial action.
* `FurtherTheorems.EtingofKazhdan.monoidalCategory`: the monoidal category of modules.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj

namespace FurtherTheorems.EtingofKazhdan

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The action of a monoid on a module. -/
abbrev act (A : C) [MonObj A] (X : C) [ModObj A X] : A ⊗ X ⟶ X :=
  γ[A, X]

/-- An isomorphism of modules from one of the underlying objects. -/
@[simps]
def modIsoMk {A : C} [MonObj A] {X Y : Mod C A} (e : X.X ≅ Y.X)
    (h : act A X.X ≫ e.hom = A ◁ e.hom ≫ act A Y.X) : X ≅ Y where
  hom := Mod.Hom.mk' e.hom h
  inv := Mod.Hom.mk' e.inv (by
    change act A Y.X ≫ e.inv = A ◁ e.inv ≫ act A X.X
    rw [Iso.comp_inv_eq, Category.assoc, h, whiskerLeft_inv_hom_assoc])
  hom_inv_id := Mod.hom_ext _ _ e.hom_inv_id
  inv_hom_id := Mod.hom_ext _ _ e.inv_hom_id

variable [BraidedCategory C] {B : C} [BimonObj B]

/-- The diagonal action on a tensor product of two modules over a bimonoid. -/
def tensorAct (X Y : C) [ModObj B X] [ModObj B Y] : B ⊗ X ⊗ Y ⟶ X ⊗ Y :=
  Δ[B] ▷ (X ⊗ Y) ≫ tensorμ B B X Y ≫ (act B X ⊗ₘ act B Y)

/-- The unit acts on a tensor product as the identity. -/
theorem one_tensorAct (X Y : C) [ModObj B X] [ModObj B Y] :
    η[B] ▷ (X ⊗ Y) ≫ tensorAct X Y = (λ_ (X ⊗ Y)).hom := by
  have h : η[B] ≫ Δ[B] = (λ_ (𝟙_ C)).inv ≫ (η[B] ⊗ₘ η[B]) := by
    rw [BimonObj.one_comul]; rfl
  rw [tensorAct, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, tensorμ_natural_left_assoc,
    tensorHom_comp_tensorHom, ModObj.one_smul_self, ModObj.one_smul_self, ← tensor_left_unitality]

/-- The diagonal action is compatible with the multiplication. -/
theorem mul_tensorAct (X Y : C) [ModObj B X] [ModObj B Y] :
    μ[B] ▷ (X ⊗ Y) ≫ tensorAct X Y = (α_ _ _ _).hom ≫ B ◁ tensorAct X Y ≫ tensorAct X Y := by
  have h : μ[B] ≫ Δ[B] = (Δ[B] ⊗ₘ Δ[B]) ≫ tensorμ B B B B ≫ (μ[B] ⊗ₘ μ[B]) :=
    BimonObj.mul_comul B
  have e : B ◁ tensorAct X Y ≫ tensorAct X Y =
      (Δ[B] ⊗ₘ Δ[B] ▷ (X ⊗ Y)) ≫ (B ⊗ B) ◁ tensorμ B B X Y ≫ tensorμ B B (B ⊗ X) (B ⊗ Y) ≫
        (B ◁ act B X ⊗ₘ B ◁ act B Y) ≫ (act B X ⊗ₘ act B Y) := by
    rw [← tensorμ_natural_right_assoc, tensorAct, whisker_exchange_assoc,
      MonoidalCategory.tensorHom_def Δ[B]]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [e, tensorAct, ← comp_whiskerRight_assoc, h]
  simp only [comp_whiskerRight, Category.assoc]
  rw [tensorμ_natural_left_assoc, tensorHom_comp_tensorHom, ModObj.mul_smul_self,
    ModObj.mul_smul_self, ← tensorHom_comp_tensorHom, tensor_associativity_assoc,
    tensorHom_comp_tensorHom, ← tensorHom_id, ← tensorHom_id, associator_naturality_assoc]

/-- The tensor product of two linear maps is linear. -/
theorem tensorAct_natural {X X' Y Y' : C} [ModObj B X] [ModObj B X'] [ModObj B Y] [ModObj B Y']
    (f : X ⟶ X') (g : Y ⟶ Y') (hf : act B X ≫ f = B ◁ f ≫ act B X')
    (hg : act B Y ≫ g = B ◁ g ≫ act B Y') :
    tensorAct (B := B) X Y ≫ (f ⊗ₘ g) = B ◁ (f ⊗ₘ g) ≫ tensorAct X' Y' := by
  rw [tensorAct, tensorAct, whisker_exchange_assoc, tensorμ_natural_right_assoc, Category.assoc,
    Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hf, hg]

/-- The trivial action on an object. -/
def trivialAct (X : C) : B ⊗ X ⟶ X :=
  ε[B] ▷ X ≫ (λ_ X).hom

/-- The unit acts trivially. -/
theorem one_trivialAct (X : C) : η[B] ▷ X ≫ trivialAct X = (λ_ X).hom := by
  rw [trivialAct, ← comp_whiskerRight_assoc, BimonObj.one_counit, id_whiskerRight,
    Category.id_comp]

/-- The trivial action is compatible with the multiplication. -/
theorem mul_trivialAct (X : C) :
    μ[B] ▷ X ≫ trivialAct X = (α_ B B X).hom ≫ B ◁ trivialAct X ≫ trivialAct X := by
  have h : μ[B] ≫ ε[B] = (ε[B] ⊗ₘ ε[B]) ≫ (λ_ (𝟙_ C)).hom := BimonObj.mul_counit B
  rw [trivialAct, ← comp_whiskerRight_assoc, h, MonoidalCategory.tensorHom_def',
    MonoidalCategory.whiskerLeft_comp, Category.assoc]
  monoidal

variable (B) in
/-- An object with the trivial action. -/
@[simps X]
def trivial (X : C) : Mod C B :=
  letI : ModObj B X := ⟨trivialAct X, one_trivialAct X, mul_trivialAct X⟩
  ⟨X⟩

/-- The associator of three modules is linear. -/
theorem tensorAct_associator (X Y Z : C) [ModObj B X] [ModObj B Y] [ModObj B Z] :
    letI : ModObj B (X ⊗ Y) := ⟨tensorAct X Y, one_tensorAct _ _, mul_tensorAct _ _⟩
    letI : ModObj B (Y ⊗ Z) := ⟨tensorAct Y Z, one_tensorAct _ _, mul_tensorAct _ _⟩
    tensorAct (B := B) (X ⊗ Y) Z ≫ (α_ X Y Z).hom =
      B ◁ (α_ X Y Z).hom ≫ tensorAct X (Y ⊗ Z) := by
  change (Δ[B] ▷ ((X ⊗ Y) ⊗ Z) ≫ tensorμ B B (X ⊗ Y) Z ≫
      ((Δ[B] ▷ (X ⊗ Y) ≫ tensorμ B B X Y ≫ (act B X ⊗ₘ act B Y)) ⊗ₘ act B Z)) ≫ (α_ X Y Z).hom =
    B ◁ (α_ X Y Z).hom ≫ Δ[B] ▷ (X ⊗ Y ⊗ Z) ≫ tensorμ B B X (Y ⊗ Z) ≫
      (act B X ⊗ₘ (Δ[B] ▷ (Y ⊗ Z) ≫ tensorμ B B Y Z ≫ (act B Y ⊗ₘ act B Z)))
  have h1 : tensorμ B B (X ⊗ Y) Z ≫
      ((Δ[B] ▷ (X ⊗ Y) ≫ tensorμ B B X Y ≫ (act B X ⊗ₘ act B Y)) ⊗ₘ act B Z) =
      Δ[B] ▷ B ▷ ((X ⊗ Y) ⊗ Z) ≫ tensorμ (B ⊗ B) B (X ⊗ Y) Z ≫ tensorμ B B X Y ▷ (B ⊗ Z) ≫
        ((act B X ⊗ₘ act B Y) ⊗ₘ act B Z) := by
    rw [← tensorHom_id Δ[B] B, tensorμ_natural_left_assoc, id_whiskerRight,
      ← tensorHom_id (tensorμ B B X Y) (B ⊗ Z), tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.id_comp]
  have h2 : tensorμ B B X (Y ⊗ Z) ≫
      (act B X ⊗ₘ (Δ[B] ▷ (Y ⊗ Z) ≫ tensorμ B B Y Z ≫ (act B Y ⊗ₘ act B Z))) =
      (B ◁ Δ[B]) ▷ (X ⊗ Y ⊗ Z) ≫ tensorμ B (B ⊗ B) X (Y ⊗ Z) ≫ (B ⊗ X) ◁ tensorμ B B Y Z ≫
        (act B X ⊗ₘ act B Y ⊗ₘ act B Z) := by
    rw [← id_tensorHom B Δ[B], tensorμ_natural_left_assoc, id_whiskerRight,
      ← id_tensorHom (B ⊗ X) (tensorμ B B Y Z), tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.id_comp, Category.id_comp]
  rw [h1, h2, Category.assoc, Category.assoc, Category.assoc, Category.assoc, associator_naturality,
    associator_monoidal_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    MonoidalCategory.tensorHom_def (α_ B B B).hom, Category.assoc]
  simp only [← comp_whiskerRight_assoc, ← ComonObj.comul_assoc]

/-- The left unitor of a module is linear. -/
theorem tensorAct_leftUnitor (X : C) [ModObj B X] :
    (Δ[B] ▷ (𝟙_ C ⊗ X) ≫ tensorμ B B (𝟙_ C) X ≫ (trivialAct (𝟙_ C) ⊗ₘ act B X)) ≫ (λ_ X).hom =
      B ◁ (λ_ X).hom ≫ act B X := by
  have h : (trivialAct (B := B) (𝟙_ C) ⊗ₘ act B X) ≫ (λ_ X).hom =
      (ε[B] ▷ 𝟙_ C ⊗ₘ 𝟙 (B ⊗ X)) ≫ (λ_ (𝟙_ C)).hom ▷ (B ⊗ X) ≫ (λ_ (B ⊗ X)).hom ≫ act B X := by
    rw [trivialAct, ← leftUnitor_naturality, MonoidalCategory.tensorHom_def, tensorHom_id,
      comp_whiskerRight, Category.assoc, Category.assoc]
  rw [Category.assoc, Category.assoc, h, ← id_whiskerRight B X, ← tensorμ_natural_left_assoc,
    ← leftUnitor_monoidal_assoc, tensorHom_id, ← comp_whiskerRight_assoc, ComonObj.counit_comul,
    MonoidalCategory.tensorHom_def]
  simp

/-- The right unitor of a module is linear. -/
theorem tensorAct_rightUnitor (X : C) [ModObj B X] :
    (Δ[B] ▷ (X ⊗ 𝟙_ C) ≫ tensorμ B B X (𝟙_ C) ≫ (act B X ⊗ₘ trivialAct (𝟙_ C))) ≫ (ρ_ X).hom =
      B ◁ (ρ_ X).hom ≫ act B X := by
  have h : (act B X ⊗ₘ trivialAct (B := B) (𝟙_ C)) ≫ (ρ_ X).hom =
      (𝟙 (B ⊗ X) ⊗ₘ ε[B] ▷ 𝟙_ C) ≫ (B ⊗ X) ◁ (λ_ (𝟙_ C)).hom ≫ (ρ_ (B ⊗ X)).hom ≫ act B X := by
    rw [trivialAct, ← rightUnitor_naturality, MonoidalCategory.tensorHom_def', id_tensorHom,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]
  rw [Category.assoc, Category.assoc, h, ← id_whiskerRight B X, ← tensorμ_natural_left_assoc,
    ← rightUnitor_monoidal_assoc, id_tensorHom, ← comp_whiskerRight_assoc, ComonObj.comul_counit,
    MonoidalCategory.tensorHom_def]
  simp

/-- The tensor product of modules over a bimonoid: the tensor product of the underlying objects with
the diagonal action. -/
local instance monoidalCategoryStruct : MonoidalCategoryStruct (Mod C B) where
  tensorObj X Y :=
    letI : ModObj B (X.X ⊗ Y.X) := ⟨tensorAct X.X Y.X, one_tensorAct _ _, mul_tensorAct _ _⟩
    ⟨X.X ⊗ Y.X⟩
  whiskerLeft X _ _ f := Mod.Hom.mk' (X.X ◁ f.hom) <| by
    rw [← id_tensorHom]
    exact tensorAct_natural _ _ (by simp) f.isModHom.smul_hom
  whiskerRight f X := Mod.Hom.mk' (f.hom ▷ X.X) <| by
    rw [← tensorHom_id]
    exact tensorAct_natural _ _ f.isModHom.smul_hom (by simp)
  tensorHom f g := Mod.Hom.mk' (f.hom ⊗ₘ g.hom)
    (tensorAct_natural _ _ f.isModHom.smul_hom g.isModHom.smul_hom)
  tensorUnit := trivial B (𝟙_ C)
  associator X Y Z := modIsoMk (α_ X.X Y.X Z.X) (tensorAct_associator _ _ _)
  leftUnitor X := modIsoMk (λ_ X.X) (tensorAct_leftUnitor X.X)
  rightUnitor X := modIsoMk (ρ_ X.X) (tensorAct_rightUnitor X.X)

/-- Whiskering of linear maps is that of the underlying maps. -/
@[simp]
theorem whiskerLeft_hom (X : Mod C B) {Y Z : Mod C B} (f : Y ⟶ Z) : (X ◁ f).hom = X.X ◁ f.hom :=
  rfl

/-- Whiskering of linear maps is that of the underlying maps. -/
@[simp]
theorem whiskerRight_hom {Y Z : Mod C B} (f : Y ⟶ Z) (X : Mod C B) : (f ▷ X).hom = f.hom ▷ X.X :=
  rfl

/-- The associator of modules is that of the underlying objects. -/
@[simp]
theorem associator_hom_hom (X Y Z : Mod C B) : (α_ X Y Z).hom.hom = (α_ X.X Y.X Z.X).hom :=
  rfl

/-- The inverse associator of modules is that of the underlying objects. -/
@[simp]
theorem associator_inv_hom (X Y Z : Mod C B) : (α_ X Y Z).inv.hom = (α_ X.X Y.X Z.X).inv :=
  rfl

/-- The modules over a bimonoid in a braided category form a monoidal category. -/
local instance monoidalCategory : MonoidalCategory (Mod C B) where
  tensorHom_def f g := Mod.hom_ext _ _ (MonoidalCategory.tensorHom_def f.hom g.hom)
  id_tensorHom_id X Y := Mod.hom_ext _ _ (MonoidalCategory.id_tensorHom_id X.X Y.X)
  tensorHom_comp_tensorHom f g f' g' :=
    Mod.hom_ext _ _ (MonoidalCategory.tensorHom_comp_tensorHom f.hom g.hom f'.hom g'.hom)
  whiskerLeft_id X Y := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_id X.X Y.X)
  id_whiskerRight X Y := Mod.hom_ext _ _ (MonoidalCategory.id_whiskerRight X.X Y.X)
  associator_naturality f g h :=
    Mod.hom_ext _ _ (MonoidalCategory.associator_naturality f.hom g.hom h.hom)
  leftUnitor_naturality f := Mod.hom_ext _ _ (MonoidalCategory.leftUnitor_naturality f.hom)
  rightUnitor_naturality f := Mod.hom_ext _ _ (MonoidalCategory.rightUnitor_naturality f.hom)
  pentagon W X Y Z := Mod.hom_ext _ _ (MonoidalCategory.pentagon W.X X.X Y.X Z.X)
  triangle X Y := Mod.hom_ext _ _ (MonoidalCategory.triangle X.X Y.X)

end FurtherTheorems.EtingofKazhdan
