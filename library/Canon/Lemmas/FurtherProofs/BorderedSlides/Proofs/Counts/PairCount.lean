/-
Sums modulo two over pairs of generators.
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Sums modulo two over pairs of generators

Modulo two the matrix of the domains between pairs is its own inverse, if no two domains with the
tip follow one another.  If a generator leads into at most one pair and at most one pair leads to a
generator, the sum over all chains is zero or one.

## Main results

* `FurtherProofs.BorderedSlides.sum_bit_mul_bit`: the inverse.
* `FurtherProofs.BorderedSlides.sum_chains`: the sum over the chains.
-/

noncomputable section

namespace FurtherProofs.BorderedSlides

open Classical in
/-- One if a statement holds and zero otherwise, modulo two. -/
def bit (p : Prop) : ZMod 2 := if p then 1 else 0

/-- A true statement. -/
theorem bit_of_pos {p : Prop} (h : p) : bit p = 1 := if_pos h

/-- A false statement. -/
theorem bit_of_neg {p : Prop} (h : ¬ p) : bit p = 0 := if_neg h

/-- The number modulo two of a set with at most one element. -/
theorem natCast_ite (p : Prop) [Decidable p] : ((if p then 1 else 0 : ℕ) : ZMod 2) = bit p := by
  by_cases h : p
  · rw [if_pos h, bit_of_pos h, Nat.cast_one]
  · rw [if_neg h, bit_of_neg h, Nat.cast_zero]

variable {P : Type*} [Fintype P]

/-- The sum with a single term. -/
theorem sum_bit_eq_mul (s : P) (x : P → ZMod 2) : ∑ p, bit (s = p) * x p = x s := by
  rw [Finset.sum_eq_single s (fun p _ hp => by rw [bit_of_neg (Ne.symm hp), zero_mul])
    fun h => absurd (Finset.mem_univ s) h, bit_of_pos rfl, one_mul]

/-- The sum with a single term. -/
theorem sum_mul_bit_eq (s : P) (x : P → ZMod 2) : ∑ p, x p * bit (p = s) = x s := by
  simp only [mul_comm (x _), eq_comm (b := s), sum_bit_eq_mul]

variable {K : P → P → Prop}

/-- **The matrix of the pairs is its own inverse.** -/
theorem sum_bit_mul_bit (hK : ∀ s p q, K s p → ¬ K p q) (s q : P) :
    ∑ p, (bit (s = p) + bit (K s p)) * (bit (p = q) + bit (K p q)) = bit (s = q) := by
  have h1 : ∑ p, bit (K s p) * bit (K p q) = 0 := Finset.sum_eq_zero fun p _ => by
    by_cases h : K s p
    · rw [bit_of_neg (hK s p q h), mul_zero]
    · rw [bit_of_neg h, zero_mul]
  simp only [add_mul, Finset.sum_add_distrib, sum_bit_eq_mul]
  simp only [mul_add, Finset.sum_add_distrib, sum_mul_bit_eq, h1, add_zero]
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **The sum over the chains.** -/
theorem sum_chains {b r : P → Prop} (hb : ∀ p q, b p → b q → p = q) (hr : ∀ p q, r p → r q → p = q)
    (hK : ∀ p, ¬ K p p) : ∑ p, (∑ q, bit (b q) * (bit (q = p) + bit (K q p))) * bit (r p) =
      bit ((∃ p, b p ∧ r p) ∨ ∃ p q, b p ∧ K p q ∧ r q) := by
  by_cases hb' : ∃ p, b p
  · obtain ⟨p, hp⟩ := hb'
    have h1 : ∀ q, bit (b q) = bit (p = q) := fun q => by
      by_cases h : p = q
      · rw [bit_of_pos h, bit_of_pos (h ▸ hp)]
      · rw [bit_of_neg h, bit_of_neg fun hq => h (hb p q hp hq)]
    simp only [h1, sum_bit_eq_mul]
    by_cases hr' : ∃ q, r q
    · obtain ⟨q, hq⟩ := hr'
      have h2 : ∀ p, bit (r p) = bit (p = q) := fun p => by
        by_cases h : p = q
        · rw [bit_of_pos h, bit_of_pos (h ▸ hq)]
        · rw [bit_of_neg h, bit_of_neg fun hp => h (hr p q hp hq)]
      simp only [h2, sum_mul_bit_eq]
      by_cases hpq : p = q
      · subst hpq
        rw [bit_of_pos rfl, bit_of_neg (hK p), add_zero, bit_of_pos (.inl ⟨p, hp, hq⟩)]
      · by_cases h3 : K p q
        · rw [bit_of_neg hpq, bit_of_pos h3, zero_add, bit_of_pos (.inr ⟨p, q, hp, h3, hq⟩)]
        · rw [bit_of_neg hpq, bit_of_neg h3, zero_add, bit_of_neg]
          rintro (⟨s, hs, hs'⟩ | ⟨s, s', hs, h4, hs'⟩)
          · exact hpq ((hb p s hp hs).trans (hr s q hs' hq))
          · rw [← hb p s hp hs, ← hr q s' hq hs'] at h4
            exact h3 h4
    · push Not at hr'
      rw [Finset.sum_eq_zero fun p _ => by rw [bit_of_neg (hr' p), mul_zero], bit_of_neg]
      rintro (⟨s, -, h⟩ | ⟨-, s, -, -, h⟩) <;> exact hr' s h
  · push Not at hb'
    simp only [bit_of_neg (hb' _), zero_mul, Finset.sum_const_zero]
    rw [bit_of_neg]
    rintro (⟨s, h, -⟩ | ⟨s, -, h, -⟩) <;> exact hb' s h

end FurtherProofs.BorderedSlides
