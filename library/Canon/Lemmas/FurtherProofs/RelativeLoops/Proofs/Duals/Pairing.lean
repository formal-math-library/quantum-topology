/-
Exact pairings from one invertible zigzag.
-/
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# An exact pairing from one zigzag

A pairing of two objects of a monoidal category with one invertible zigzag is exact as soon as the
endomorphisms of one of them are determined by their composites with the pairing.

## Main statements

* `FurtherProofs.RelativeLoops.nonempty_exactPairing_of_injective`
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherProofs.RelativeLoops

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- One invertible zigzag gives an exact pairing when the endomorphisms of the other object are
determined by their composites with the pairing. -/
theorem nonempty_exactPairing_of_injective {x y : C} (e : x ⊗ y ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ y ⊗ x)
    (h : IsIso (x ◁ c ≫ (α_ x y x).inv ≫ e ▷ x))
    (hi : Function.Injective fun g : y ⟶ y => x ◁ g ≫ e) : Nonempty (ExactPairing y x) := by
  let z := x ◁ c ≫ (α_ x y x).inv ≫ e ▷ x
  have ht (t : x ⟶ x) : x ◁ (c ≫ y ◁ t) ≫ (α_ x y x).inv ≫ e ▷ x = z ≫ 𝟙_ C ◁ t := by
    simp only [z, MonoidalCategory.whiskerLeft_comp, Category.assoc, ← whisker_exchange,
      tensor_whiskerLeft, Iso.inv_hom_id_assoc]
  let η := c ≫ y ◁ ((λ_ x).inv ≫ inv z ≫ (ρ_ x).hom)
  have hη : x ◁ η ≫ (α_ x y x).inv ≫ e ▷ x = (ρ_ x).hom ≫ (λ_ x).inv := by
    rw [ht, id_whiskerLeft]
    simp
  refine ⟨⟨η, e, hη, ?_⟩⟩
  have key : x ◁ ((λ_ y).inv ≫ (η ▷ y ≫ (α_ y x y).hom ≫ y ◁ e) ≫ (ρ_ y).hom) ≫ e = e := by
    calc
      _ = 𝟙 _ ⊗≫ x ◁ η ▷ y ⊗≫ ((x ⊗ y) ◁ e ≫ e ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ (x ◁ η ≫ (α_ x y x).inv ≫ e ▷ x) ▷ y ⊗≫ e := by
        rw [whisker_exchange]
        monoidal
      _ = e := by
        rw [hη]
        monoidal
  have := hi (a₂ := 𝟙 y) (key.trans (by simp))
  rwa [Iso.inv_comp_eq, ← Iso.eq_comp_inv, Category.comp_id] at this

end FurtherProofs.RelativeLoops
