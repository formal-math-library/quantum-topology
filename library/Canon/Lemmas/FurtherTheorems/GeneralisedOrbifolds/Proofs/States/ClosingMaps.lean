/-
Maps on the legs of closed and bent coupons.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Turns

/-!
# Maps on the legs of closed and bent coupons

Maps on the legs of a coupon pass the turns that close or bend some of these legs.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.closeCrossed_map`: a coupon whose second legs are closed.
* `FurtherTheorems.GeneralisedOrbifolds.bendTop_map`, `bendBottom_map`: a coupon with one leg of each
  side bent.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {P Q P₁ Q₁ Q' Q₁' P' P₁' : C} {V U V₁ U₁ U' U₁' V' V₁' : C}

/-- Maps of the legs pass a coupon whose second legs are closed. -/
theorem closeCrossed_map {p : P ⟶ V} {q : Q ⟶ U} {p₁ : P₁ ⟶ V₁} {q₁ : Q₁ ⟶ U₁} {q' : Q' ⟶ U'}
    {q₁' : Q₁' ⟶ U₁'} {x : Q' ⊗ Q₁' ⟶ Q₁' ⊗ Q'} {y : U' ⊗ U₁' ⟶ U₁' ⊗ U'} {e : Q₁ ⊗ Q₁' ⟶ 𝟙_ C}
    {d : U₁ ⊗ U₁' ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ Q ⊗ Q'} {b : 𝟙_ C ⟶ U ⊗ U'} {f : P ⊗ Q ⟶ P₁ ⊗ Q₁}
    {g : V ⊗ U ⟶ V₁ ⊗ U₁} (hx : (q' ⊗ₘ q₁') ≫ y = x ≫ (q₁' ⊗ₘ q'))
    (he : (q₁ ⊗ₘ q₁') ≫ d = e) (hc : c ≫ (q ⊗ₘ q') = b)
    (hf : (p ⊗ₘ q) ≫ g = f ≫ (p₁ ⊗ₘ q₁)) :
    (p ⊗ₘ q₁') ≫ closeCrossed y d b g = closeCrossed x e c f ≫ (p₁ ⊗ₘ q') := by
  have h₁ : q₁' ≫ (λ_ U₁').inv ≫ b ▷ U₁' ≫ (α_ U U' U₁').hom ≫ U ◁ y ≫ (α_ U U₁' U').inv =
      ((λ_ Q₁').inv ≫ c ▷ Q₁' ≫ (α_ Q Q' Q₁').hom ≫ Q ◁ x ≫ (α_ Q Q₁' Q').inv) ≫
        ((q ⊗ₘ q₁') ⊗ₘ q') := by
    subst hc
    simp only [Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, comp_whiskerRight_assoc,
      ← tensorHom_def_assoc, associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, hx,
      ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality]
  have h₂ : (p ⊗ₘ (q ⊗ₘ q₁')) ≫ (α_ V U U₁').inv ≫ g ▷ U₁' ≫ (α_ V₁ U₁ U₁').hom ≫ V₁ ◁ d ≫
      (ρ_ V₁).hom =
      ((α_ P Q Q₁').inv ≫ f ▷ Q₁' ≫ (α_ P₁ Q₁ Q₁').hom ≫ P₁ ◁ e ≫ (ρ_ P₁).hom) ≫ p₁ := by
    subst he
    simp only [Category.assoc]
    rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, hf,
      ← whiskerRight_comp_tensorHom_assoc, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc, tensorHom_def'_assoc, rightUnitor_naturality]
  rw [closeCrossed_eq, closeCrossed_eq, tensorHom_comp_whiskerLeft_assoc, h₁,
    ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight, h₂, ← whiskerRight_comp_tensorHom, Category.assoc, Category.assoc]

/-- Maps of the legs pass a coupon with its first output bent down and its second input bent up. -/
theorem bendTop_map {p : P ⟶ V} {q : Q ⟶ U} {p₁ : P₁ ⟶ V₁} {q₁ : Q₁ ⟶ U₁} {q' : Q' ⟶ U'}
    {p₁' : P₁' ⟶ V₁'} {e : P₁' ⊗ P₁ ⟶ 𝟙_ C} {d : V₁' ⊗ V₁ ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ Q ⊗ Q'}
    {b : 𝟙_ C ⟶ U ⊗ U'} {f : P ⊗ Q ⟶ P₁ ⊗ Q₁} {g : V ⊗ U ⟶ V₁ ⊗ U₁}
    (he : (p₁' ⊗ₘ p₁) ≫ d = e) (hc : c ≫ (q ⊗ₘ q') = b) (hf : (p ⊗ₘ q) ≫ g = f ≫ (p₁ ⊗ₘ q₁)) :
    (p₁' ⊗ₘ p) ≫ bendTop d b g = bendTop e c f ≫ (q₁ ⊗ₘ q') := by
  subst he hc
  rw [bendTop_eq, bendTop_eq]
  have h : ((p₁' ⊗ₘ p) ⊗ₘ q) ≫ (α_ V₁' V U).hom ≫ V₁' ◁ g ≫ (α_ V₁' V₁ U₁).inv ≫ d ▷ U₁ ≫
      (λ_ U₁).hom = ((α_ P₁' P Q).hom ≫ P₁' ◁ f ≫ (α_ P₁' P₁ Q₁).inv ≫ ((p₁' ⊗ₘ p₁) ≫ d) ▷ Q₁ ≫
        (λ_ Q₁).hom) ≫ q₁ := by
    simp only [Category.assoc]
    rw [associator_naturality_assoc, tensorHom_comp_whiskerLeft_assoc, hf,
      ← whiskerLeft_comp_tensorHom_assoc, associator_inv_naturality_assoc,
      tensorHom_comp_whiskerRight_assoc, tensorHom_def_assoc, leftUnitor_naturality]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp,
    Category.assoc, ← tensorHom_def'_assoc, associator_inv_naturality_assoc,
    tensorHom_comp_whiskerRight, h, ← whiskerRight_comp_tensorHom, Category.assoc, Category.assoc,
    Category.assoc]

/-- Maps of the legs pass a coupon with its first input bent up and its second output bent down. -/
theorem bendBottom_map {p : P ⟶ V} {q : Q ⟶ U} {p₁ : P₁ ⟶ V₁} {q₁ : Q₁ ⟶ U₁} {p' : P' ⟶ V'}
    {q₁' : Q₁' ⟶ U₁'} {e : Q₁ ⊗ Q₁' ⟶ 𝟙_ C} {d : U₁ ⊗ U₁' ⟶ 𝟙_ C} {c : 𝟙_ C ⟶ P' ⊗ P}
    {b : 𝟙_ C ⟶ V' ⊗ V} {f : P ⊗ Q ⟶ P₁ ⊗ Q₁} {g : V ⊗ U ⟶ V₁ ⊗ U₁}
    (he : (q₁ ⊗ₘ q₁') ≫ d = e) (hc : c ≫ (p' ⊗ₘ p) = b) (hf : (p ⊗ₘ q) ≫ g = f ≫ (p₁ ⊗ₘ q₁)) :
    (q ⊗ₘ q₁') ≫ bendBottom d b g = bendBottom e c f ≫ (p' ⊗ₘ p₁) := by
  subst he hc
  rw [bendBottom_eq, bendBottom_eq]
  have h : (p ⊗ₘ (q ⊗ₘ q₁')) ≫ (α_ V U U₁').inv ≫ g ▷ U₁' ≫ (α_ V₁ U₁ U₁').hom ≫ V₁ ◁ d ≫
      (ρ_ V₁).hom = ((α_ P Q Q₁').inv ≫ f ▷ Q₁' ≫ (α_ P₁ Q₁ Q₁').hom ≫
        P₁ ◁ ((q₁ ⊗ₘ q₁') ≫ d) ≫ (ρ_ P₁).hom) ≫ p₁ := by
    simp only [Category.assoc]
    rw [associator_inv_naturality_assoc, tensorHom_comp_whiskerRight_assoc, hf,
      ← whiskerRight_comp_tensorHom_assoc, associator_naturality_assoc,
      tensorHom_comp_whiskerLeft_assoc, tensorHom_def'_assoc, rightUnitor_naturality]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, comp_whiskerRight, Category.assoc,
    ← tensorHom_def_assoc, associator_naturality_assoc, tensorHom_comp_whiskerLeft, h,
    ← whiskerLeft_comp_tensorHom, Category.assoc, Category.assoc, Category.assoc]

end FurtherTheorems.GeneralisedOrbifolds
