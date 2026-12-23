/-
The labelled categorifications of a ring with given eigenvalues, from models with the
multiplicities of one labelled categorification.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.EqualMultiplicities
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Existence of a marked categorification

* `TubaWenzl.BraidedCategorification.exists_marked_of_model`: a labelled category with the
  multiplicities of a marked labelled categorification of a ring is one, with its own eigenvalues.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace TubaWenzl.BraidedCategorification

universe w v u v₂ u₂

variable {A : Type w} [Ring A] {B : Set A}
  (𝒞₀ : BraidedCategorification.{0, w, v₂, u₂} ℂ B)

/-- **A model with the multiplicities of a marked categorification.** It categorifies the ring,
labelled with the marks at the diagrams of one and of two boxes, and its eigenvalues are kept. -/
theorem exists_marked_of_model {S : Set YoungDiagram} {X₀ : YoungDiagram → 𝒞₀.C}
    (h₀ : IsBoxRuleLabelling S X₀) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S) {x : A × A × A}
    (hx : 𝒞₀.iso.1 x.1 = GrothendieckRing.mk (X₀ oneBox) ∧
      𝒞₀.iso.1 x.2.1 = GrothendieckRing.mk (X₀ twoRow) ∧
      𝒞₀.iso.1 x.2.2 = GrothendieckRing.mk (X₀ twoCol))
    {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] [IsSemisimple C] [IsTensor ℂ C] {Y : YoungDiagram → C}
    (hY : IsBoxRuleLabelling S Y) {a b c : ℂ}
    (heig : HasEigenvalues (Y oneBox) (Y twoRow) (Y twoCol) a b c)
    (hN : ∀ μ ∈ S, ∀ ν ∈ S, ∀ l ∈ S, Module.finrank ℂ (Y ν ⟶ Y μ ⊗ Y l) =
      Module.finrank ℂ (X₀ ν ⟶ X₀ μ ⊗ X₀ l)) :
    ∃ (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C),
      IsBoxRuleLabelling S X ∧
      (𝒞.iso.1 x.1 = GrothendieckRing.mk (X oneBox) ∧
        𝒞.iso.1 x.2.1 = GrothendieckRing.mk (X twoRow) ∧
        𝒞.iso.1 x.2.2 = GrothendieckRing.mk (X twoCol)) ∧
      HasEigenvalues (X oneBox) (X twoRow) (X twoCol) a b c := by
  obtain ⟨i, hi⟩ := 𝒞₀.exists_of_finrank_eq h₀ hY hN
  have key : ∀ {μ}, μ ∈ S → ∀ {y}, 𝒞₀.iso.1 y = GrothendieckRing.mk (X₀ μ) →
      i.1 y = GrothendieckRing.mk (Y μ) := fun {μ} hμ {y} hy => by
    rw [← hi μ hμ, ← hy, RingEquiv.symm_apply_apply]
  exact ⟨{ C := C, iso := i }, Y, hY, ⟨key h₀.2.1 hx.1, key h₂ hx.2.1, key h₁₁ hx.2.2⟩, heig⟩

end TubaWenzl.BraidedCategorification
