/-
Comparing the corners of homotopy pullback squares.
-/
import Canon.Lemmas.HigherCat.HomotopyPullback

/-!
# A map of homotopy pullback squares

If a map between two homotopy pullback squares is a weak homotopy equivalence on the three corners
other than the fibre product, it is one on the fibre product. This is the step of an induction on a
Postnikov tower by square-zero extensions.

## Main results

* `HigherCat.IsHomotopyPullback.isWeakEquivalence_of_map`
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

variable {W X Y Z W' X' Y' Z' : SSet.{u}} {a : W ⟶ X} {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
  {a' : W' ⟶ X'} {b' : W' ⟶ Y'} {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'}

/-- A map of homotopy pullback squares that is a weak homotopy equivalence on three corners is one
on the fourth. -/
theorem IsHomotopyPullback.isWeakEquivalence_of_map (h : IsHomotopyPullback a b f g)
    (h' : IsHomotopyPullback a' b' f' g') {ω : W ⟶ W'} {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'}
    (hα : IsWeakEquivalence α) (hβ : IsWeakEquivalence β) (hγ : IsWeakEquivalence γ)
    (ha : a ≫ α = ω ≫ a') (hb : b ≫ β = ω ≫ b') (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') :
    IsWeakEquivalence ω := by
  obtain ⟨w', X₁, Y₁, Z₁, α₁, β₁, γ₁, f₁, g₁, w₂, hX, hY, hZ, hα₁, hβ₁, hγ₁, hf₁, hg₁, hl⟩ := h'
  have w₁ : (a ≫ α ≫ α₁) ≫ f₁ = (b ≫ β ≫ β₁) ≫ g₁ := by
    simp only [Category.assoc] at w₂ ⊢
    rw [reassoc_of% ha, reassoc_of% hb, w₂]
  have hl₁ := (isHomotopyPullback_iff_of_replacement h.w (hα.comp hα₁) (hβ.comp hβ₁) (hγ.comp hγ₁)
    (by rw [← Category.assoc, hf, Category.assoc, hf₁, Category.assoc])
    (by rw [← Category.assoc, hg, Category.assoc, hg₁, Category.assoc]) w₁).1 h
  have e : hoPullback.lift w₁ = ω ≫ hoPullback.lift w₂ := by
    rw [hoPullback.comp_lift]
    exact hoPullback.lift_congr _ (by rw [← Category.assoc, ha, Category.assoc])
      (by rw [← Category.assoc, hb, Category.assoc])
  rw [e] at hl₁
  exact IsWeakEquivalence.of_comp_right hl hl₁

end HigherCat
