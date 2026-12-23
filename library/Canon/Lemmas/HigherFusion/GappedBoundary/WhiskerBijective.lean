/-
Invertibility of a unit from bijective whiskering.
-/
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# A unit made invertible by bijective whiskering

Let `f ⊣ g` and `k ⊣ h` in a bicategory, with `f` and `k` composable. If whiskering by `k` is
bijective on 2-morphisms `A ≫ f ⟶ f` for every endomorphism `A` of the source of `f`, then the
unit of `k ⊣ h` whiskered by `f` and by `g` is invertible.

* `CategoryTheory.Bicategory.Adjunction.isIso_whisker_unit_of_bijective`
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {f : a ⟶ b} {g : b ⟶ a} {k : b ⟶ c}
  {h : c ⟶ b}

/-- A morphism is invertible when composition with it is bijective from every object. -/
theorem isIso_of_bijective_comp {𝒞 : Type*} [Category 𝒞] {X Y : 𝒞} (w : X ⟶ Y)
    (hw : ∀ A : 𝒞, Function.Bijective fun t : A ⟶ X => t ≫ w) : IsIso w := by
  obtain ⟨s, hs⟩ := (hw Y).2 (𝟙 Y)
  exact ⟨s, (hw X).1 (by simp [hs]), hs⟩

/-- **The unit is invertible after whiskering by an arrow and its right adjoint**, when whiskering
by the left adjoint is bijective on the 2-morphisms into that arrow. -/
theorem Adjunction.isIso_whisker_unit_of_bijective (adjf : f ⊣ g) (adjk : k ⊣ h)
    (hk : ∀ A : a ⟶ a, Function.Bijective fun t : A ≫ f ⟶ f => t ▷ k) :
    IsIso (((ρ_ f).inv ≫ f ◁ adjk.unit ≫ (α_ f k h).inv) ▷ g) := by
  let v : f ⟶ (f ≫ k) ≫ h := (ρ_ f).inv ≫ f ◁ adjk.unit ≫ (α_ f k h).inv
  have hv : ∀ A : a ⟶ a, Function.Bijective fun t : A ≫ f ⟶ f => t ≫ v := fun A => by
    have e : (fun t : A ≫ f ⟶ f => t ≫ v) = fun t => adjk.homEquiv₂ (t ▷ k) := by
      funext t
      rw [Adjunction.homEquiv₂_apply]
      calc t ≫ v = 𝟙 _ ⊗≫ (t ▷ 𝟙 b ≫ f ◁ adjk.unit) ⊗≫ 𝟙 _ := by simp only [v]; bicategory
        _ = 𝟙 _ ⊗≫ ((A ≫ f) ◁ adjk.unit ≫ t ▷ (k ≫ h)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
        _ = _ := by bicategory
    rw [e]
    exact adjk.homEquiv₂.bijective.comp (hk A)
  refine isIso_of_bijective_comp (v ▷ g) fun A => ?_
  have e : (fun t : A ⟶ f ≫ g => t ≫ v ▷ g) =
      adjf.homEquiv₂ ∘ (fun t => t ≫ v) ∘ adjf.homEquiv₂.symm := by
    funext t
    obtain ⟨t, rfl⟩ := adjf.homEquiv₂.surjective t
    simp only [Function.comp_apply, Equiv.symm_apply_apply]
    simp only [Adjunction.homEquiv₂_apply]
    simp
  rw [e]
  exact adjf.homEquiv₂.bijective.comp ((hv A).comp adjf.homEquiv₂.symm.bijective)

end CategoryTheory.Bicategory
