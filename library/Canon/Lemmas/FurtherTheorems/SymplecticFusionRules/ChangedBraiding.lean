/-
Braidings with given eigenvalues in one orbit of sign and inversion.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Assembly.OrbitEquivalence
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Changes of a braiding

* `FurtherTheorems.SymplecticFusionRules.exists_braiding`: the inverse, the negative and the negative
  of the inverse of the braiding of an odd object with itself belong to braidings of the category,
  and their eigenvalues are the inverses, the negatives and the negatives of the inverses.
-/

open CategoryTheory MonoidalCategory TensorCat TubaWenzl groupCohomology

namespace FurtherTheorems.SymplecticFusionRules

universe w v u

variable {A : Type w} [Ring A] {B : Set A} (𝒞 : BraidedCategorification.{0, w, v, u} ℂ B)

/-- The negated braiding of an odd object with itself is the negative of its braiding. -/
theorem braiding_negate_hom (γ : Grading (Multiplicative (ZMod 2)) 𝒞.C) {X : 𝒞.C}
    (hX : γ.component (Multiplicative.ofAdd 1) X) :
    ((𝒞.negate γ).braided.braiding X X).hom = -(𝒞.braided.braiding X X).hom := by
  refine (Grading.twistBraiding_hom_of_mem γ _ hX hX).trans ?_
  have hc : cyclicBraid (-1 : ℂˣ) (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd 1) =
      -1 := pow_one _
  rw [hc, Units.val_neg, Units.val_one, neg_one_smul]

/-- For eigenvalues in the orbit of those of the braiding there is a braiding that has them. -/
theorem exists_braiding (γ : Grading (Multiplicative (ZMod 2)) 𝒞.C) {X Y Z : 𝒞.C}
    (hX : γ.component (Multiplicative.ofAdd 1) X) {a b c a' b' c' : ℂ}
    (he : HasEigenvalues X Y Z a b c)
    (horb : a' = a ∧ b' = b ∧ c' = c ∨ a' = a⁻¹ ∧ b' = b⁻¹ ∧ c' = c⁻¹ ∨
      a' = -a ∧ b' = -b ∧ c' = -c ∨ a' = -a⁻¹ ∧ b' = -b⁻¹ ∧ c' = -c⁻¹) :
    ∃ β : BraidedCategory 𝒞.C,
      (β.braiding X X = 𝒞.braided.braiding X X ∨ β.braiding X X = (𝒞.braided.braiding X X).symm ∨
        (β.braiding X X).hom = -(𝒞.braided.braiding X X).hom ∨
          (β.braiding X X).hom = -(𝒞.braided.braiding X X).inv) ∧
      HasEigenvalues (C := ({ 𝒞 with braided := β } : BraidedCategorification ℂ B).C) X Y Z
        a' b' c' := by
  rcases horb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨𝒞.braided, Or.inl rfl, he⟩
  · exact ⟨𝒞.reverse.braided, Or.inr (Or.inl rfl), 𝒞.hasEigenvalues_reverse he⟩
  · exact ⟨(𝒞.negate γ).braided, Or.inr (Or.inr (Or.inl (braiding_negate_hom 𝒞 γ hX))),
      𝒞.hasEigenvalues_negate γ hX he⟩
  · exact ⟨(𝒞.reverse.negate γ).braided,
      Or.inr (Or.inr (Or.inr (braiding_negate_hom 𝒞.reverse γ hX))),
      𝒞.reverse.hasEigenvalues_negate γ hX (𝒞.hasEigenvalues_reverse he)⟩

end FurtherTheorems.SymplecticFusionRules
