import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Mates and whiskering

Let `l₁ ⊣ r₁` and `l₂ ⊣ r₂` be adjunctions in a bicategory and `β : g ≫ l₂ ⟶ l₁ ≫ h` an invertible
2-cell with an invertible mate.  Then whiskering with `h` is bijective on the 2-cells `r₂ ≫ x ⟶ y`
as soon as whiskering with `g` is bijective on the 2-cells `x ⟶ l₂ ≫ y`.

## Main results

* `CategoryTheory.Bicategory.bijective_whiskerLeft_of_isIso_mate`
-/

universe w v u

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c d e : B} {g : a ⟶ c} {h : b ⟶ d} {l₁ : a ⟶ b}
  {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)

/-- Transposition commutes with whiskering, up to the 2-cell `β` and its mate. -/
theorem mateEquiv_whiskerRight_homEquiv₁ (β : g ≫ l₂ ⟶ l₁ ≫ h) {x : c ⟶ e} {y : d ⟶ e}
    (ψ : x ⟶ l₂ ≫ y) :
    (α_ _ _ _).inv ≫ mateEquiv adj₁ adj₂ β ▷ x ≫ (α_ _ _ _).hom ≫ h ◁ adj₂.homEquiv₁ ψ =
      adj₁.homEquiv₁ (g ◁ ψ ≫ (α_ _ _ _).inv ≫ β ▷ y ≫ (α_ _ _ _).hom) := by
  rw [mateEquiv_apply', Adjunction.homEquiv₁_apply, Adjunction.homEquiv₁_apply]
  calc
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ▷ x ⊗≫ r₁ ◁ β ▷ (r₂ ≫ x) ⊗≫
        (adj₁.counit ▷ (h ≫ r₂ ≫ x) ≫ 𝟙 b ◁ (h ◁ (r₂ ◁ ψ ⊗≫ adj₂.counit ▷ y))) ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ adj₂.unit ▷ x ⊗≫ r₁ ◁ (β ▷ (r₂ ≫ x) ≫
        (l₁ ≫ h) ◁ (r₂ ◁ ψ ⊗≫ adj₂.counit ▷ y)) ⊗≫ adj₁.counit ▷ (h ≫ 𝟙 d ≫ y) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ (adj₂.unit ▷ x ≫ (l₂ ≫ r₂) ◁ ψ) ⊗≫ r₁ ◁ g ◁ l₂ ◁ adj₂.counit ▷ y ⊗≫
        r₁ ◁ β ▷ y ⊗≫ adj₁.counit ▷ h ▷ y ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = 𝟙 _ ⊗≫ r₁ ◁ g ◁ ψ ⊗≫ r₁ ◁ g ◁ leftZigzag adj₂.unit adj₂.counit ▷ y ⊗≫
        r₁ ◁ β ▷ y ⊗≫ adj₁.counit ▷ h ▷ y ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      bicategory
    _ = _ := by
      rw [adj₂.left_triangle]
      bicategory

/-- Let a square of left adjoints commute and its mate be invertible.  Whiskering with `h` is
bijective on 2-cells out of `r₂ ≫ x` if whiskering with `g` is so on the corresponding ones. -/
theorem bijective_whiskerLeft_of_isIso_mate (β : g ≫ l₂ ⟶ l₁ ≫ h) [IsIso β]
    [IsIso (mateEquiv adj₁ adj₂ β)] {x : c ⟶ e} {y : d ⟶ e}
    (hg : Function.Bijective fun ψ : x ⟶ l₂ ≫ y => g ◁ ψ) :
    Function.Bijective fun φ : r₂ ≫ x ⟶ y => h ◁ φ := by
  let i : r₁ ≫ g ≫ x ≅ h ≫ r₂ ≫ x :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (asIso (mateEquiv adj₁ adj₂ β)) x ≪≫ α_ _ _ _
  let j : g ≫ l₂ ≫ y ≅ l₁ ≫ h ≫ y := (α_ _ _ _).symm ≪≫ whiskerRightIso (asIso β) y ≪≫ α_ _ _ _
  have key : (fun φ : r₂ ≫ x ⟶ y => h ◁ φ) ∘ adj₂.homEquiv₁ =
      i.homFromEquiv ∘ adj₁.homEquiv₁ ∘ j.homToEquiv ∘ fun ψ : x ⟶ l₂ ≫ y => g ◁ ψ :=
    funext fun ψ => (Iso.eq_inv_comp i).2 (by
      simpa [i, j] using mateEquiv_whiskerRight_homEquiv₁ adj₁ adj₂ β ψ)
  rw [← Function.Bijective.of_comp_iff _ adj₂.homEquiv₁.bijective, key]
  exact i.homFromEquiv.bijective.comp
    (adj₁.homEquiv₁.bijective.comp (j.homToEquiv.bijective.comp hg))

end CategoryTheory.Bicategory
