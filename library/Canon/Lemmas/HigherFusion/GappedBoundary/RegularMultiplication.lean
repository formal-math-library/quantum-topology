/-
The multiplication of a tensor category from a bilinear functor of module categories.
-/
import Canon.Lemmas.TensorCat.LineatorComp
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Category

/-!
# The multiplication through a bilinear functor of module categories

Let `M` be a left and `G` a right `C`-module category, `B : M × G → P` a functor of two
variables that commutes with the left action on `M` and the right action on `G`, and
`v : P ⥤ C` a functor that commutes with both. Objects `m₁` and `g₀` with
`v (B (m₁, g₀)) ≅ 𝟙` give isomorphisms `v (B (x ⊙ₗ m₁, g₀ ⊙ᵣ y)) ≅ x ⊗ y`, and these commute
with left and with right multiplication.

* `HigherFusion.regularMultiplication`
* `HigherFusion.regularMultiplication_left`, `HigherFusion.regularMultiplication_right`
-/

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe v u

noncomputable section

namespace HigherFusion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [MonoidalLeftAction C M]
  {G : Type u} [Category.{v} G] [MonoidalRightAction C G]
  {P : Type u} [Category.{v} P] [MonoidalLeftAction C P] [MonoidalRightAction C P]
  [TensorCat.BimoduleCategory C C P]
  (B : M ⥤ G ⥤ P) [∀ g, (B.flip.obj g).LeftLinear C] [∀ m, (B.obj m).RightLinear C]
  (v : P ⥤ C) [v.LeftLinear C] [v.RightLinear C] {m₁ : M} {g₀ : G}
  (ν : v.obj ((B.obj m₁).obj g₀) ≅ 𝟙_ C)

/-- The isomorphism `v (B (x ⊙ₗ m₁, g₀)) ≅ x`. -/
def regularMultiplicationUnit (x : C) : v.obj ((B.obj (x ⊙ₗ m₁)).obj g₀) ≅ x :=
  v.mapIso (Functor.LeftLinear.μₗIso (B.flip.obj g₀) x m₁).symm ≪≫
    (Functor.LeftLinear.μₗIso v x _).symm ≪≫ whiskerLeftIso x ν ≪≫ ρ_ x

/-- The isomorphism `v (B (x ⊙ₗ m₁, g₀ ⊙ᵣ y)) ≅ x ⊗ y`. -/
def regularMultiplicationApp (x y : C) :
    v.obj ((B.obj (x ⊙ₗ m₁)).obj (g₀ ⊙ᵣ y)) ≅ x ⊗ y :=
  v.mapIso (Functor.RightLinear.μᵣIso (B.obj (x ⊙ₗ m₁)) g₀ y).symm ≪≫
    (Functor.RightLinear.μᵣIso v _ y).symm ≪≫
      whiskerRightIso (regularMultiplicationUnit B v ν x) y

omit [MonoidalRightAction C G] [MonoidalRightAction C P] [TensorCat.BimoduleCategory C C P]
  [∀ m, (B.obj m).RightLinear C] [v.RightLinear C] in
theorem regularMultiplicationUnit_hom (x : C) :
    (regularMultiplicationUnit B v ν x).hom =
      v.map (δₗ (B.flip.obj g₀) x m₁) ≫ δₗ v x ((B.obj m₁).obj g₀) ≫ x ◁ ν.hom ≫ (ρ_ x).hom :=
  rfl

omit [TensorCat.BimoduleCategory C C P] in
theorem regularMultiplicationApp_hom (x y : C) :
    (regularMultiplicationApp B v ν x y).hom =
      v.map (δᵣ (B.obj (x ⊙ₗ m₁)) g₀ y) ≫ δᵣ v ((B.obj (x ⊙ₗ m₁)).obj g₀) y ≫
        (regularMultiplicationUnit B v ν x).hom ▷ y :=
  rfl

variable (hB₁ : ∀ {m m' : M} (f : m ⟶ m') (g : G) (c : C),
    (B.map f).app (g ⊙ᵣ c) ≫ δᵣ (B.obj m') g c = δᵣ (B.obj m) g c ≫ (B.map f).app g ⊵ᵣ c)

/-- The isomorphisms `v (B (x ⊙ₗ m₁, g₀ ⊙ᵣ y)) ≅ x ⊗ y`, natural in both variables. -/
def regularMultiplication :
    ((MonoidalLeftAction.curriedAction C M).flip.obj m₁ ⋙ B ⋙
        (Functor.whiskeringLeft C G P).obj
          ((MonoidalRightAction.curriedAction C G).flip.obj g₀)) ⋙
      (Functor.whiskeringRight C P C).obj v ≅ curriedTensor C :=
  NatIso.ofComponents
    (fun x => NatIso.ofComponents (fun y => regularMultiplicationApp B v ν x y)
      fun {y y'} f => by
        change v.map ((B.obj (x ⊙ₗ m₁)).map (g₀ ⊴ᵣ f)) ≫
            (regularMultiplicationApp B v ν x y').hom =
          (regularMultiplicationApp B v ν x y).hom ≫ x ◁ f
        rw [regularMultiplicationApp_hom, regularMultiplicationApp_hom]
        rw [← Functor.map_comp_assoc, δᵣ_naturality_right, Functor.map_comp_assoc,
          δᵣ_naturality_right_assoc]
        simp [whisker_exchange])
    fun {x x'} f => by
      ext y
      change v.map ((B.map (f ⊵ₗ m₁)).app (g₀ ⊙ᵣ y)) ≫
          (regularMultiplicationApp B v ν x' y).hom =
        (regularMultiplicationApp B v ν x y).hom ≫ f ▷ y
      have hu : v.map ((B.map (f ⊵ₗ m₁)).app g₀) ≫ (regularMultiplicationUnit B v ν x').hom =
          (regularMultiplicationUnit B v ν x).hom ≫ f := by
        have h : (B.map (f ⊵ₗ m₁)).app g₀ ≫ δₗ (B.flip.obj g₀) x' m₁ =
            δₗ (B.flip.obj g₀) x m₁ ≫ f ⊵ₗ (B.obj m₁).obj g₀ :=
          δₗ_naturality_left (B.flip.obj g₀) f m₁
        rw [regularMultiplicationUnit_hom, regularMultiplicationUnit_hom,
          ← Functor.map_comp_assoc, h, Functor.map_comp_assoc, δₗ_naturality_left_assoc]
        simp [← whisker_exchange_assoc]
      rw [regularMultiplicationApp_hom, regularMultiplicationApp_hom, ← Functor.map_comp_assoc,
        hB₁, Functor.map_comp_assoc, δᵣ_naturality_left_assoc]
      simp [← comp_whiskerRight, hu]

variable (hB₂ : ∀ (a : C) (m : M) (g : G) (c : C),
    δₗ (B.flip.obj (g ⊙ᵣ c)) a m ≫ a ⊴ₗ δᵣ (B.obj m) g c =
      δᵣ (B.obj (a ⊙ₗ m)) g c ≫ δₗ (B.flip.obj g) a m ⊵ᵣ c ≫
        (TensorCat.BimoduleCategory.middleAssocIso a ((B.obj m).obj g) c).hom)
  (hv : ∀ (a : C) (p : P) (c : C),
    v.map (TensorCat.BimoduleCategory.middleAssocIso a p c).hom ≫ δₗ v a (p ⊙ᵣ c) ≫
        a ◁ δᵣ v p c =
      δᵣ v (a ⊙ₗ p) c ≫ δₗ v a p ▷ c ≫ (α_ a (v.obj p) c).hom)

include hB₁ hB₂ hv in
/-- The multiplication isomorphisms commute with left multiplication. -/
theorem regularMultiplication_left (a x y : C) :
    v.map ((B.map (αₗ a x m₁).hom).app (g₀ ⊙ᵣ y) ≫
          δₗ (B.flip.obj (g₀ ⊙ᵣ y)) a (x ⊙ₗ m₁)) ≫
        δₗ v a ((B.obj (x ⊙ₗ m₁)).obj (g₀ ⊙ᵣ y)) ≫
          a ◁ (regularMultiplicationApp B v ν x y).hom =
      (regularMultiplicationApp B v ν (a ⊗ x) y).hom ≫ (α_ a x y).hom := by
  have hu : v.map ((B.map (αₗ a x m₁).hom).app g₀) ≫ v.map (δₗ (B.flip.obj g₀) a (x ⊙ₗ m₁)) ≫
      δₗ v a ((B.obj (x ⊙ₗ m₁)).obj g₀) ≫ a ◁ (regularMultiplicationUnit B v ν x).hom =
        (regularMultiplicationUnit B v ν (a ⊗ x)).hom := by
    have h : δₗ (B.flip.obj g₀) (a ⊗ x) m₁ ≫ (αₗ a x ((B.obj m₁).obj g₀)).hom =
        (B.map (αₗ a x m₁).hom).app g₀ ≫ δₗ (B.flip.obj g₀) a (x ⊙ₗ m₁) ≫
          a ⊴ₗ δₗ (B.flip.obj g₀) x m₁ :=
      δₗ_associativity (B.flip.obj g₀) a x m₁
    rw [regularMultiplicationUnit_hom, regularMultiplicationUnit_hom]
    simp only [whiskerLeft_comp]
    have h' : δₗ v a ((B.obj (x ⊙ₗ m₁)).obj g₀) ≫ a ◁ v.map (δₗ (B.flip.obj g₀) x m₁) =
        v.map (a ⊴ₗ δₗ (B.flip.obj g₀) x m₁) ≫ δₗ v a (x ⊙ₗ (B.obj m₁).obj g₀) :=
      (δₗ_naturality_right v a _).symm
    rw [reassoc_of% h', ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, Category.assoc, ← h,
      Functor.map_comp_assoc]
    have h'' : δₗ v (a ⊗ x) ((B.obj m₁).obj g₀) ≫ (α_ a x (v.obj ((B.obj m₁).obj g₀))).hom =
        v.map (αₗ a x ((B.obj m₁).obj g₀)).hom ≫ δₗ v a (x ⊙ₗ (B.obj m₁).obj g₀) ≫
          a ◁ δₗ v x ((B.obj m₁).obj g₀) :=
      δₗ_associativity v a x _
    rw [← reassoc_of% h'']
    simp
  have e₁ : v.map (δₗ (B.flip.obj (g₀ ⊙ᵣ y)) a (x ⊙ₗ m₁)) ≫
      δₗ v a ((B.obj (x ⊙ₗ m₁)).obj (g₀ ⊙ᵣ y)) ≫ a ◁ v.map (δᵣ (B.obj (x ⊙ₗ m₁)) g₀ y) ≫
        a ◁ δᵣ v ((B.obj (x ⊙ₗ m₁)).obj g₀) y =
      v.map (δᵣ (B.obj (a ⊙ₗ x ⊙ₗ m₁)) g₀ y) ≫ δᵣ v ((B.obj (a ⊙ₗ x ⊙ₗ m₁)).obj g₀) y ≫
        v.map (δₗ (B.flip.obj g₀) a (x ⊙ₗ m₁)) ▷ y ≫
          δₗ v a ((B.obj (x ⊙ₗ m₁)).obj g₀) ▷ y ≫ (α_ a _ y).hom := by
    have h : δₗ v a ((B.obj (x ⊙ₗ m₁)).obj (g₀ ⊙ᵣ y)) ≫
        a ◁ v.map (δᵣ (B.obj (x ⊙ₗ m₁)) g₀ y) =
          v.map (a ⊴ₗ δᵣ (B.obj (x ⊙ₗ m₁)) g₀ y) ≫ δₗ v a (_ ⊙ᵣ y) :=
      (δₗ_naturality_right v a _).symm
    have h' : δᵣ v ((B.obj (a ⊙ₗ x ⊙ₗ m₁)).obj g₀) y ≫
        v.map (δₗ (B.flip.obj g₀) a (x ⊙ₗ m₁)) ▷ y =
          v.map (δₗ (B.flip.obj g₀) a (x ⊙ₗ m₁) ⊵ᵣ y) ≫ δᵣ v (a ⊙ₗ _) y :=
      (δᵣ_naturality_left v _ y).symm
    rw [reassoc_of% h, reassoc_of% h', ← Functor.map_comp_assoc, hB₂, Functor.map_comp_assoc,
      Functor.map_comp_assoc, hv]
    rfl
  rw [regularMultiplicationApp_hom, regularMultiplicationApp_hom, ← hu]
  simp only [Functor.map_comp, whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  rw [reassoc_of% e₁, ← Functor.map_comp_assoc, hB₁, Functor.map_comp_assoc,
    δᵣ_naturality_left_assoc]
  simp

omit [TensorCat.BimoduleCategory C C P] in
/-- The multiplication isomorphisms commute with right multiplication. -/
theorem regularMultiplication_right (x y a : C) :
    v.map ((B.obj (x ⊙ₗ m₁)).map (αᵣ g₀ y a).hom ≫ δᵣ (B.obj (x ⊙ₗ m₁)) (g₀ ⊙ᵣ y) a) ≫
        δᵣ v ((B.obj (x ⊙ₗ m₁)).obj (g₀ ⊙ᵣ y)) a ≫
          (regularMultiplicationApp B v ν x y).hom ▷ a =
      (regularMultiplicationApp B v ν x (y ⊗ a)).hom ≫ (α_ x y a).inv := by
  set m := x ⊙ₗ m₁
  have h : δᵣ (B.obj m) g₀ (y ⊗ a) ≫ (αᵣ ((B.obj m).obj g₀) y a).hom =
      (B.obj m).map (αᵣ g₀ y a).hom ≫ δᵣ (B.obj m) (g₀ ⊙ᵣ y) a ≫ δᵣ (B.obj m) g₀ y ⊵ᵣ a :=
    δᵣ_associativity (B.obj m) g₀ y a
  have h' : δᵣ v ((B.obj m).obj (g₀ ⊙ᵣ y)) a ≫ v.map (δᵣ (B.obj m) g₀ y) ▷ a =
      v.map (δᵣ (B.obj m) g₀ y ⊵ᵣ a) ≫ δᵣ v (_ ⊙ᵣ y) a :=
    (δᵣ_naturality_left v _ a).symm
  have h'' : δᵣ v ((B.obj m).obj g₀) (y ⊗ a) ≫ (α_ (v.obj ((B.obj m).obj g₀)) y a).inv =
      v.map (αᵣ ((B.obj m).obj g₀) y a).hom ≫ δᵣ v (_ ⊙ᵣ y) a ≫
        δᵣ v ((B.obj m).obj g₀) y ▷ a :=
    δᵣ_associativity v _ y a
  rw [regularMultiplicationApp_hom, regularMultiplicationApp_hom]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h', ← Functor.map_comp_assoc, Category.assoc, ← h, Functor.map_comp_assoc,
    ← reassoc_of% h'']
  simp [m]

end HigherFusion
