/-
Uniqueness of the categories of a classical group, from reference categories.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.Classical
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.ParameterUnique

/-!
# Uniqueness for a classical ring

Two categorifications labelled by one set whose one-box objects have the eigenvalues and the
self-duality scalar of one member of a family have power towers over one parameter, so a reference
category for this parameter makes them equivalent.

* `TubaWenzl.sq_ne_neg_one_of_classicalValue`: `q ^ 2 ≠ -1` for a classical value.
* `TubaWenzl.classical_equivalence`: uniqueness in the form of the classification.
-/

open CategoryTheory MonoidalCategory TensorCat KazhdanWenzl

namespace TubaWenzl

universe w' w v u

variable {A : Type w} [Ring A] {B : Set A}

/-- A classical value does not square to `-1`. -/
theorem sq_ne_neg_one_of_classicalValue {q : ℂ} (h : IsClassicalValue q) : q ^ 2 ≠ -1 := by
  intro e
  rcases h with rfl | rfl | h
  · norm_num at e
  · norm_num at e
  · exact h (isOfFinOrder_iff_pow_eq_one.2 ⟨4, by norm_num, by linear_combination (q ^ 2 - 1) * e⟩)

/-- The data of a family are the parameters of its member. -/
theorem HasFamilyData.hasParameters {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [BraidedCategory C] {ε : ℂ} {n : ℕ} {X : YoungDiagram → C} {q : ℂˣ} {γ : ℂ}
    (h : HasFamilyData ε n X q γ) {P : Param ℂ} (hq : P.q = q) (hr : (P.r : ℂ) = ε * (q : ℂ) ^ n)
    (hd : P.d = 1 + ε * qInt q n) : StatementNotions.HasParameters X P γ := by
  rw [StatementNotions.HasParameters, hq, hr, hd]
  exact h

/-- **Uniqueness for the categories of a classical ring.** -/
theorem classical_equivalence {S : Set YoungDiagram} {ε : ℂ} {n : ℕ}
    (hS : ∀ μ ∈ S, ∀ ν ≤ μ, ν ∈ S) (h₂ : twoRow ∈ S) (h₁₁ : twoCol ∈ S)
    (href : ∀ q : ℂˣ, IsClassicalValue (q : ℂ) → ∃ P : Param ℂ, P.q = q ∧
      (P.r : ℂ) = ε * (q : ℂ) ^ n ∧ P.d = 1 + ε * qInt q n ∧ HasReference.{w', v, u} S P)
    (𝒞 𝒞' : BraidedCategorification.{0, w, v, u} ℂ B) (X : YoungDiagram → 𝒞.C)
    (X' : YoungDiagram → 𝒞'.C) (hX : IsBoxRuleLabelling S X) (hX' : IsBoxRuleLabelling S X')
    (q : ℂˣ) (γ : ℂ) (hq : IsClassicalValue (q : ℂ)) (hγ : γ ^ 4 = 1)
    (h : HasFamilyData ε n X q γ) (h' : HasFamilyData ε n X' q γ) :
    ∃ (F : 𝒞.C ⥤ 𝒞'.C) (_ : F.Braided),
      IsBraidedEquivalence ℂ F ∧ Nonempty (F.obj (X oneBox) ≅ X' oneBox) := by
  have := 𝒞.isSemisimple
  have := 𝒞'.isSemisimple
  have := 𝒞.isTensor
  have := 𝒞'.isTensor
  obtain ⟨P, hPq, hPr, hPd, hR⟩ := href q hq
  exact exists_equivalence_of_hasParameters (.of_le hS) h₂ h₁₁
    (hPq ▸ sq_ne_neg_one_of_classicalValue hq) hR hX hX' hγ (h.hasParameters hPq hPr hPd)
    (h'.hasParameters hPq hPr hPd)

end TubaWenzl
