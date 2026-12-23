/-
Induction on ribbon graphs.
-/
import Canon.TensorCat.AdjoinMorphisms

/-!
# Induction on ribbon graphs

Every ribbon graph is built from framed tangles and coupons by composition and tensor product.

* `TensorCat.WithCoupons.hom_induction`: a property of the framed tangles and the coupons that
  passes to composites and tensor products holds for all ribbon graphs.
-/

open CategoryTheory MonoidalCategory TangleB

universe w

namespace TensorCat.WithCoupons

variable {ι : Type w} {dom cod : ι → FT}

/-- **Induction on ribbon graphs.** -/
theorem hom_induction {P : ∀ {X Y : WithCoupons dom cod}, (X ⟶ Y) → Prop}
    (of : ∀ {A B : FT} (f : A ⟶ B), P (inclusion.map f)) (coupon : ∀ i, P (coupon i))
    (comp : ∀ {X Y Z : WithCoupons dom cod} (f : X ⟶ Y) (g : Y ⟶ Z), P f → P g → P (f ≫ g))
    (tensor : ∀ {X Y X' Y' : WithCoupons dom cod} (f : X ⟶ Y) (g : X' ⟶ Y'),
      P f → P g → P (f ⊗ₘ g)) {X Y : WithCoupons dom cod} (f : X ⟶ Y) : P f := by
  have h {A B : FT} (e : CouponExpr dom cod A B) :
      P (X := inclusion.obj A) (Y := inclusion.obj B) (Quotient.mk (setoid FT.twist dom cod A B) e) := by
    induction e with
    | of f => exact of f
    | coupon i => exact coupon i
    | comp f g hf hg => exact comp _ _ hf hg
    | tensor f g hf hg => exact tensor _ _ hf hg
  exact Quotient.inductionOn f h

end TensorCat.WithCoupons
