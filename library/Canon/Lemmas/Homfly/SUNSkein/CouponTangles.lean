/-
Framed tangles among the ribbon graphs.
-/
import Canon.TensorCat.AdjoinMorphisms

/-!
# Framed tangles among the ribbon graphs

An expression without coupons is worth a framed tangle, so framed tangles that are not isotopic are
different ribbon graphs.

## Main results

* `TensorCat.WithCoupons.of_injective`: framed tangles that are not isotopic stay different.
* `TensorCat.WithCoupons.coupon_ne_of`: a coupon is no framed tangle.
-/

open CategoryTheory MonoidalCategory TangleB

noncomputable section

universe w

namespace TensorCat.WithCoupons

variable {ι : Type w} {dom cod : ι → FT}

/-- The framed tangle of an expression in which no coupon occurs. -/
def tangleOf : ∀ {X Y : FT}, CouponExpr dom cod X Y → Option (X ⟶ Y)
  | _, _, .of f => some f
  | _, _, .coupon _ => none
  | _, _, .comp f g => Option.map₂ (· ≫ ·) (tangleOf f) (tangleOf g)
  | _, _, .tensor f g => Option.map₂ (· ⊗ₘ ·) (tangleOf f) (tangleOf g)

/-- Isotopic expressions have the same framed tangle. -/
theorem tangleOf_eq_of_isotopic {X Y : FT} {f g : CouponExpr dom cod X Y}
    (h : CouponExpr.Isotopic FT.twist f g) : tangleOf f = tangleOf g := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp_congr _ _ ih ih' => exact congrArg₂ _ ih ih'
  | tensor_congr _ _ ih ih' => exact congrArg₂ _ ih ih'
  | of_comp | of_tensor => rfl
  | id_comp f => cases h : tangleOf f <;> simp [tangleOf, h]
  | comp_id f => cases h : tangleOf f <;> simp [tangleOf, h]
  | assoc f g h =>
    cases hf : tangleOf f <;> cases hg : tangleOf g <;> cases hh : tangleOf h <;>
      simp [tangleOf, hf, hg, hh]
  | tensor_comp f g f' g' =>
    cases hf : tangleOf f <;> cases hg : tangleOf g <;> cases hf' : tangleOf f' <;>
      cases hg' : tangleOf g' <;> simp [tangleOf, hf, hg, hf', hg']
  | associator_naturality f g h =>
    cases hf : tangleOf f <;> cases hg : tangleOf g <;> cases hh : tangleOf h <;>
      simp [tangleOf, hf, hg, hh]
  | leftUnitor_naturality f => cases h : tangleOf f <;> simp [tangleOf, h]
  | rightUnitor_naturality f => cases h : tangleOf f <;> simp [tangleOf, h]
  | braiding_naturality f g =>
    cases hf : tangleOf f <;> cases hg : tangleOf g <;> simp [tangleOf, hf, hg]
  | twist_naturality f =>
    cases h : tangleOf f with
    | none => simp [tangleOf, h]
    | some t => simpa [tangleOf, h] using FT.twist.hom.naturality t

/-- **Framed tangles that are not isotopic are different ribbon graphs.** -/
theorem of_injective {X Y : WithCoupons dom cod} :
    Function.Injective (of : (ends X ⟶ ends Y) → (X ⟶ Y)) := fun _ _ h =>
  Option.some_injective _ (congrArg (fun f : X ⟶ Y => Quotient.liftOn f tangleOf
    fun _ _ h => tangleOf_eq_of_isotopic h) h)

/-- A coupon is no framed tangle. -/
theorem coupon_ne_of (i : ι) (f : dom i ⟶ cod i) :
    (coupon i : (inclusion.obj (dom i) : WithCoupons dom cod) ⟶ _) ≠ inclusion.map f := fun h =>
  Option.some_ne_none f (congrArg (fun f : (inclusion.obj (dom i) : WithCoupons dom cod) ⟶
    inclusion.obj (cod i) => Quotient.liftOn f tangleOf fun _ _ h => tangleOf_eq_of_isotopic h)
      h).symm

end TensorCat.WithCoupons
