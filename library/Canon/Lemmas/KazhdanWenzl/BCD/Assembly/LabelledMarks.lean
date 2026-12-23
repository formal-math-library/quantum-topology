/-
Marked objects of a categorification as labelled objects, and allowed triples.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.BoxLevel
import Canon.Lemmas.KazhdanWenzl.BCD.Eigenvalues
import Canon.Lemmas.KazhdanWenzl.BCD.Families
import Mathlib.Analysis.Complex.Basic

/-!
# Marked objects and allowed triples

* `TubaWenzl.BraidedCategorification.exists_labelling_marks`: if one categorification of a ring
  is labelled with the marked elements at the diagrams of one and of two boxes, every other is,
  with any given objects of the marked elements at these diagrams up to isomorphism.
* `TubaWenzl.exists_normalised_sign`: a triple with a fourth root of unity `γ` is one with
  `γ = 1` or `γ = i`, after a common change of sign of `q` and `r`.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TubaWenzl

universe w' w v u v₂ u₂

namespace BraidedCategorification

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}
  (𝒞₀ : BraidedCategorification.{w', w, v, u} k B)
  (𝒞 : BraidedCategorification.{w', w, v₂, u₂} k B)

/-- From one labelled categorification with three marked elements at the diagrams of one and two
boxes, a labelling of any other by which given objects of the marked elements are those of these
diagrams. -/
theorem exists_labelling_marks {S : Set YoungDiagram} {X₀ : YoungDiagram → 𝒞₀.C}
    (h : IsBoxRuleLabelling S X₀) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) {x : A × A × A}
    (hx : 𝒞₀.iso.1 x.1 = GrothendieckRing.mk (X₀ oneBox) ∧
      𝒞₀.iso.1 x.2.1 = GrothendieckRing.mk (X₀ twoRow) ∧
      𝒞₀.iso.1 x.2.2 = GrothendieckRing.mk (X₀ twoCol))
    {Y Y₂ Y₁₁ : 𝒞.C}
    (hY : 𝒞.iso.1 x.1 = GrothendieckRing.mk Y ∧ 𝒞.iso.1 x.2.1 = GrothendieckRing.mk Y₂ ∧
      𝒞.iso.1 x.2.2 = GrothendieckRing.mk Y₁₁) :
    ∃ X : YoungDiagram → 𝒞.C, IsBoxRuleLabelling S X ∧ Nonempty (X oneBox ≅ Y) ∧
      Nonempty (X twoRow ≅ Y₂) ∧ Nonempty (X twoCol ≅ Y₁₁) := by
  obtain ⟨X, hX, hval⟩ := 𝒞₀.exists_labelling 𝒞 h
  have key : ∀ {μ}, μ ∈ S → ∀ {a Z}, 𝒞₀.iso.1 a = GrothendieckRing.mk (X₀ μ) →
      𝒞.iso.1 a = GrothendieckRing.mk Z → Nonempty (X μ ≅ Z) := by
    intro μ hμ a Z ha hZ
    refine 𝒞.nonempty_iso_of_iso_eq_mk ?_ hZ
    rw [← hval μ hμ, ← ha, RingEquiv.symm_apply_apply]
  exact ⟨X, hX, key h.2.1 hx.1 hY.1, key h₂ hx.2.1 hY.2.1, key h₁₁ hx.2.2 hY.2.2⟩

end BraidedCategorification

/-- A triple with `γ ^ 4 = 1` is one with `γ = 1` or `γ = i` after a common sign. -/
theorem exists_normalised_sign {γ : ℂ} (hγ : γ ^ 4 = 1) :
    ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ (s * γ = 1 ∨ s * γ = Complex.I) := by
  have h : (γ - 1) * (γ + 1) * ((γ - Complex.I) * (γ + Complex.I)) = 0 := by
    linear_combination hγ - (γ ^ 2 - 1) * Complex.I_sq
  rcases mul_eq_zero.1 h with h | h <;> rcases mul_eq_zero.1 h with h | h
  · exact ⟨1, Or.inl rfl, Or.inl (by rw [one_mul]; exact sub_eq_zero.1 h)⟩
  · exact ⟨-1, Or.inr rfl, Or.inl (by linear_combination -h)⟩
  · exact ⟨1, Or.inl rfl, Or.inr (by rw [one_mul]; exact sub_eq_zero.1 h)⟩
  · exact ⟨-1, Or.inr rfl, Or.inr (by linear_combination -h)⟩

end TubaWenzl
