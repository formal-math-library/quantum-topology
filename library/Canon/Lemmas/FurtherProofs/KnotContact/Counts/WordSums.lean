/-
Elements of a free algebra as sums of words with integers.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.WordCount
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Conormal

/-!
# An element is the sum of its words

## Main results

* `KnotContact.eq_sum_of_wordCount`: an element whose words are among finitely many is their sum
  with the integers `KnotContact.wordCount`.
-/

noncomputable section

namespace KnotContact

/-- A monomial is a product of units. -/
theorem single_one_eq_prod (a : Fin 3 → ℤ) :
    (AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm a) 1 : Coefficient) =
      (∏ i, coefficientUnit i ^ a i : Coefficientˣ) := by
  have h1 : ∏ i, coefficientUnit i ^ a i = Units.map (AddMonoidAlgebra.of ℤ (Fin 3 →₀ ℤ))
      (toUnits (Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm a))) := by
    have h2 : Finsupp.equivFunOnFinite.symm a = ∑ i, a i • Finsupp.single i (1 : ℤ) := by
      ext j
      simp [Finsupp.single_apply]
    rw [h2, ofAdd_sum, map_prod, map_prod]
    simp only [ofAdd_zsmul, map_zpow]
    rfl
  rw [h1]
  rfl

/-- An element is the sum of its words. -/
theorem eq_sum_of_wordCount {X ι : Type*} [Fintype ι] {f : ι → List X × (Fin 3 → ℤ)}
    (hf : Function.Injective f) {p : FreeAlgebra Coefficient X}
    (hp : ∀ w a, wordCount w a p ≠ 0 → (w, a) ∈ Set.range f) :
    p = ∑ i, ((wordCount (f i).1 (f i).2 p : ℤ) : Coefficient) •
      ((∏ k, coefficientUnit k ^ (f i).2 k : Coefficientˣ) : Coefficient) •
        ((f i).1.map (FreeAlgebra.ι Coefficient)).prod := by
  classical
  have h1 (a : Fin 3 → ℤ) (z : ℤ) : (z : Coefficient) *
      ((∏ k, coefficientUnit k ^ a k : Coefficientˣ) : Coefficient) =
        AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm a) z := by
    rw [← single_one_eq_prod, ← zsmul_eq_mul, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  refine ext_wordCount fun w a => ?_
  simp only [smul_smul, h1, map_sum, wordCount_single_smul]
  by_cases h2 : (w, a) ∈ Set.range f
  · obtain ⟨i, hi⟩ := h2
    rw [Finset.sum_eq_single i, hi]
    · simp
    · intro j _ hj
      refine if_neg fun h3 => hj (hf ?_)
      rw [hi]
      exact Prod.ext h3.1.symm h3.2.symm
    · simp
  · rw [Finset.sum_eq_zero]
    · by_contra h3
      exact h2 (hp w a h3)
    · intro j _
      exact if_neg fun h3 => h2 ⟨j, Prod.ext h3.1.symm h3.2.symm⟩

/-- The integers of one word without a monomial. -/
theorem wordCount_word {X : Type*} [DecidableEq X] (w w' : List X) (a : Fin 3 → ℤ) :
    wordCount w a (w'.map (FreeAlgebra.ι Coefficient)).prod = if w = w' ∧ a = 0 then 1 else 0 := by
  have h := wordCount_single_smul w w' a 0 1
  rwa [single_one_eq_prod, Finset.prod_eq_one fun i _ => zpow_zero _, Units.val_one, one_smul] at h

end KnotContact
