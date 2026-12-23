import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Relations between the elements of a regular family

Let `y` be a finite family of elements of a commutative ring that is a regular sequence in every
order.  The relations between the elements `y i`, and the relations between these relations, are
combinations of the trivial ones: the Koszul complex of `y` is exact in its first two places.

## Main results

* `HigherCat.GammaExt.exists_alternating_of_sum_eq_zero`: relations come from alternating matrices.
* `HigherCat.GammaExt.exists_alternating_of_sum_eq_zero_two`: relations between alternating matrices
  come from alternating tensors with three indices.
-/

namespace HigherCat.GammaExt

section Koszul

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [CommRing S]

/-- The elements `y i` form a regular sequence in every order: if `a * y p` is a combination of the
elements `y i` with `i` in a set that does not contain `p`, then so is `a`. -/
def IsRegularFamily (y : ι → S) : Prop :=
  ∀ (s : Finset ι) (p : ι), p ∉ s → ∀ (a : S) (r : ι → S), (∀ i ∉ s, r i = 0) →
    ∑ i, r i * y i = a * y p → ∃ r' : ι → S, (∀ i ∉ s, r' i = 0) ∧ ∑ i, r' i * y i = a

/-- A relation between the elements of a regular family is a combination of the trivial ones. -/
theorem exists_alternating_of_sum_eq_zero {y : ι → S} (hy : IsRegularFamily y) (s : Finset ι) :
    ∀ a : ι → S, (∀ i ∉ s, a i = 0) → ∑ i, a i * y i = 0 →
      ∃ b : ι → ι → S, (∀ i j, b i j + b j i = 0) ∧ (∀ i ∉ s, ∀ j, b i j = 0) ∧
        ∀ i, ∑ j, b i j * y j = a i := by
  induction s using Finset.induction_on with
  | empty => exact fun a ha _ => ⟨fun _ _ => 0, by simp, by simp, fun i => by simp [ha i]⟩
  | insert p s hp ih =>
    intro a ha h
    obtain ⟨r, hr, hra⟩ := hy s p hp (a p) (fun i => if i = p then 0 else - a i)
      (fun i hi => by
        by_cases hip : i = p
        · rw [if_pos hip]
        · rw [if_neg hip, ha i (by simp [hip, hi]), neg_zero]) (by
        have h1 : ∑ i, (if i = p then 0 else - a i) * y i = ∑ i, ((if i = p then a i * y i else 0)
            - a i * y i) := Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        rw [h1, Finset.sum_sub_distrib, h, sub_zero]
        simp)
    obtain ⟨b, hb₁, hb₂, hb₃⟩ := ih (fun i => a i + r i * y p - if i = p then a p else 0)
      (fun i hi => by
        by_cases hip : i = p
        · subst hip
          rw [if_pos rfl, hr i hi]
          ring
        · rw [if_neg hip, hr i hi, ha i (by simp [hip, hi])]
          ring) (by
        have h1 : ∑ i, (a i + r i * y p - if i = p then a p else 0) * y i =
            ∑ i, a i * y i + y p * ∑ i, r i * y i - ∑ i, if i = p then a p * y i else 0 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        rw [h1, h, hra]
        simp
        ring)
    refine ⟨fun i j => b i j - (if j = p then r i else 0) + if i = p then r j else 0,
      fun i j => ?_, fun i hi j => ?_, fun i => ?_⟩
    · linear_combination hb₁ i j
    · have hi' : i ≠ p ∧ i ∉ s := by simpa using hi
      simp [hb₂ i hi'.2, hr i hi'.2, hi'.1]
    · have h1 : ∑ j, (b i j - (if j = p then r i else 0) + if i = p then r j else 0) * y j =
          ∑ j, b i j * y j - (∑ j, if j = p then r i * y j else 0) +
            (if i = p then 1 else 0) * ∑ j, r j * y j := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [h1, hb₃, hra]
      by_cases hip : i = p
      · subst hip
        simp
      · simp [hip]

/-- An alternating relation between the relations of a regular family is a combination of the
trivial ones. -/
theorem exists_alternating_of_sum_eq_zero_two {y : ι → S} (hy : IsRegularFamily y)
    (h2 : ∀ x : S, x + x = 0 → x = 0) (s : Finset ι) :
    ∀ b : ι → ι → S, (∀ i j, b i j + b j i = 0) → (∀ i ∉ s, ∀ j, b i j = 0) →
      (∀ i, ∑ j, b i j * y j = 0) →
      ∃ c : ι → ι → ι → S, (∀ i j k, c i j k + c i k j = 0) ∧ (∀ i j k, c i j k + c j i k = 0) ∧
        ∀ i j, ∑ k, c i j k * y k = b i j := by
  induction s using Finset.induction_on with
  | empty =>
    exact fun b _ hb _ => ⟨fun _ _ _ => 0, by simp, by simp, fun i j => by simp [hb i]⟩
  | insert p s hp ih =>
    intro b hb₁ hb₂ hb₃
    have hpp : b p p = 0 := h2 _ (hb₁ p p)
    have hb₄ : ∀ i ∉ s, b p i = 0 := fun i hi => by
      by_cases hip : i = p
      · rw [hip, hpp]
      · have h := hb₁ i p
        rwa [hb₂ i (by simp [hip, hi]), zero_add] at h
    obtain ⟨e, he₁, he₂, he₃⟩ := exists_alternating_of_sum_eq_zero hy s (b p) hb₄ (hb₃ p)
    obtain ⟨c, hc₁, hc₂, hc₃⟩ := ih
      (fun i j => b i j - e i j * y p - (if i = p then b p j else 0) + if j = p then b p i else 0)
      (fun i j => by linear_combination hb₁ i j - y p * he₁ i j)
      (fun i hi j => by
        by_cases hip : i = p
        · subst hip
          simp [he₂ i hi, hpp]
        · simp [hip, he₂ i hi, hb₂ i (by simp [hip, hi]), hb₄ i hi]) (fun i => by
        have h1 : ∑ j, (b i j - e i j * y p - (if i = p then b p j else 0) +
            if j = p then b p i else 0) * y j = ∑ j, b i j * y j - y p * ∑ j, e i j * y j -
            (if i = p then 1 else 0) * ∑ j, b p j * y j +
              ∑ j, if j = p then b p i * y j else 0 := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        rw [h1, hb₃, hb₃, he₃]
        simp
        ring)
    refine ⟨fun i j k => c i j k + (if k = p then e i j else 0) + (if i = p then e j k else 0) -
      if j = p then e i k else 0, fun i j k => ?_, fun i j k => ?_, fun i j => ?_⟩
    · have h3 : (if i = p then e j k else 0) + (if i = p then e k j else 0) = 0 := by
        split_ifs
        · exact he₁ j k
        · exact add_zero 0
      linear_combination hc₁ i j k + h3
    · have h3 : (if k = p then e i j else 0) + (if k = p then e j i else 0) = 0 := by
        split_ifs
        · exact he₁ i j
        · exact add_zero 0
      linear_combination hc₂ i j k + h3
    · have h1 : ∑ k, (c i j k + (if k = p then e i j else 0) + (if i = p then e j k else 0) -
          if j = p then e i k else 0) * y k = ∑ k, c i j k * y k +
            (∑ k, if k = p then e i j * y k else 0) + (if i = p then 1 else 0) * ∑ k, e j k * y k -
            (if j = p then 1 else 0) * ∑ k, e i k * y k := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by split_ifs <;> ring
      rw [h1, hc₃, he₃, he₃]
      simp
      ring

end Koszul

end HigherCat.GammaExt
