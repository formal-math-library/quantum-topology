/-
The braided functor out of the category of ribbon graphs.
-/
import Canon.TensorCat.AdjoinMorphisms
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Values of ribbon graphs

A braided functor `F` from the framed tangles to `D` that carries the full turns to a natural
automorphism `θ'` of the identity of `D`, with a morphism `F (dom i) ⟶ F (cod i)` for every coupon,
extends to a braided functor on the category of ribbon graphs, which carries the twist to `θ'`.

## Main definitions and results

* `TensorCat.WithCoupons.lift`: the functor.
* `TensorCat.WithCoupons.lift_map_of`, `TensorCat.WithCoupons.lift_map_coupon`,
  `TensorCat.WithCoupons.lift_map_twist`: its values.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal TangleB

noncomputable section

universe w v u v' u'

namespace TensorCat.WithCoupons

variable {ι : Type w} {D : Type u} [Category.{v} D] [MonoidalCategory D] [BraidedCategory D]
  {θ' : 𝟭 D ≅ 𝟭 D}

section Expressions

variable {C : Type u'} [Category.{v'} C] [MonoidalCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {dom cod : ι → C} (F : C ⥤ D) [F.Braided] (t : ∀ i, F.obj (dom i) ⟶ F.obj (cod i))

/-- The value of an expression under `F`, a coupon `i` having the value `t i`. -/
def exprValue : ∀ {X Y : C}, CouponExpr dom cod X Y → (F.obj X ⟶ F.obj Y)
  | _, _, .of f => F.map f
  | _, _, .coupon i => t i
  | _, _, .comp f g => exprValue f ≫ exprValue g
  | _, _, .tensor f g => δ F _ _ ≫ (exprValue f ⊗ₘ exprValue g) ≫ μ F _ _

/-- Equivalent expressions have one value. -/
theorem exprValue_eq_of_isotopic (hθ : ∀ X, F.map (θ.hom.app X) = θ'.hom.app (F.obj X)) {X Y : C}
    {f g : CouponExpr dom cod X Y} (h : CouponExpr.Isotopic θ f g) :
    exprValue F t f = exprValue F t g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' => simp only [exprValue, ih, ih']
  | tensor_congr _ _ ih ih' => simp only [exprValue, ih, ih']
  | of_comp f g => exact F.map_comp f g
  | of_tensor f g => exact Functor.Monoidal.map_tensor F f g
  | id_comp => simp [exprValue]
  | comp_id => simp [exprValue]
  | assoc => simp [exprValue]
  | tensor_comp =>
    simp only [exprValue, Category.assoc, Functor.Monoidal.μ_δ_assoc,
      tensorHom_comp_tensorHom_assoc]
  | associator_naturality f g h =>
    simp only [exprValue, Functor.Monoidal.map_associator, Category.assoc]
    simp [← tensorHom_id, ← id_tensorHom, tensorHom_comp_tensorHom_assoc]
    rw [← Category.id_comp (exprValue F t h), ← tensorHom_comp_tensorHom]
    simp only [Category.assoc, associator_naturality_assoc, tensorHom_comp_tensorHom_assoc,
      Category.comp_id, Category.id_comp]
  | leftUnitor_naturality f =>
    simp only [exprValue, CategoryTheory.Functor.map_id, Functor.Monoidal.map_leftUnitor,
      Category.assoc, Functor.Monoidal.μ_δ_assoc, id_tensorHom]
    rw [whisker_exchange_assoc, leftUnitor_naturality]
  | rightUnitor_naturality f =>
    simp only [exprValue, CategoryTheory.Functor.map_id, Functor.Monoidal.map_rightUnitor,
      Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_id]
    rw [← whisker_exchange_assoc, rightUnitor_naturality]
  | braiding_naturality f g =>
    simp only [exprValue, Functor.map_braiding, Category.assoc, Functor.Monoidal.μ_δ_assoc]
    rw [BraidedCategory.braiding_naturality_assoc]
  | twist_naturality f =>
    simp only [exprValue, hθ]
    exact θ'.hom.naturality _

/-- The tensor product of an expression with an object on the right. -/
theorem μ_natural_left {X Y : C} (f : CouponExpr dom cod X Y) (Z : C) :
    exprValue F t f ▷ F.obj Z ≫ μ F Y Z = μ F X Z ≫ exprValue F t (f.tensor (.of (𝟙 Z))) := by
  simp [exprValue]

/-- The tensor product of an expression with an object on the left. -/
theorem μ_natural_right (Z : C) {X Y : C} (f : CouponExpr dom cod X Y) :
    F.obj Z ◁ exprValue F t f ≫ μ F Z Y = μ F Z X ≫ exprValue F t (.tensor (.of (𝟙 Z)) f) := by
  simp [exprValue]

end Expressions

variable {dom cod : ι → FT} (F : FT ⥤ D) [F.Braided] (t : ∀ i, F.obj (dom i) ⟶ F.obj (cod i))
  (hθ : ∀ X, F.map (FT.twist.hom.app X) = θ'.hom.app (F.obj X))

/-- **The extension of a braided functor on the framed tangles to the ribbon graphs.** -/
def lift : WithCoupons dom cod ⥤ D where
  obj X := F.obj (ends X)
  map f := Quotient.liftOn f (exprValue F t) fun _ _ h => exprValue_eq_of_isotopic F t hθ h
  map_id X := F.map_id (ends X)
  map_comp f g := Quotient.inductionOn₂ f g fun _ _ => rfl

/-- The extension on a framed tangle. -/
theorem lift_map_of {X Y : WithCoupons dom cod} (f : ends X ⟶ ends Y) :
    (lift F t hθ).map (of f : X ⟶ Y) = F.map f :=
  rfl

/-- The extension on a coupon. -/
theorem lift_map_coupon (i : ι) : (lift F t hθ).map (coupon i) = t i :=
  rfl

/-- The extension carries the twist to `θ'`. -/
theorem lift_map_twist (X : WithCoupons dom cod) :
    (lift F t hθ).map (twist.hom.app X) = θ'.hom.app ((lift F t hθ).obj X) :=
  hθ (ends X)

/-- The extension is monoidal, with the structure of `F`. -/
instance liftMonoidal : (lift F t hθ).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Functor.Monoidal.εIso F
      μIso := fun X Y => Functor.Monoidal.μIso F (ends X) (ends Y)
      μIso_hom_natural_left := fun f Z =>
        Quotient.inductionOn f fun e => μ_natural_left F t e (ends Z)
      μIso_hom_natural_right := fun Z f =>
        Quotient.inductionOn f fun e => μ_natural_right F t (ends Z) e
      associativity := fun X Y Z =>
        Functor.LaxMonoidal.associativity (F := F) (ends X) (ends Y) (ends Z)
      left_unitality := fun X => Functor.LaxMonoidal.left_unitality (F := F) (ends X)
      right_unitality := fun X => Functor.LaxMonoidal.right_unitality (F := F) (ends X) }

/-- The extension is braided. -/
instance liftBraided : (lift F t hθ).Braided where
  braided X Y := Functor.LaxBraided.braided (F := F) (ends X) (ends Y)

end TensorCat.WithCoupons
