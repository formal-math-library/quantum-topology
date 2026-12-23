import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Short characteristic vectors and changemakers

The characteristic vectors of the cubic lattice `ℤⁿ` are those with all coordinates odd, and the
short ones are those with all coordinates `±1`.  Let `σ` have norm `p`.  If, for `2 i ≤ p`, a short
characteristic vector pairs with `σ` into the class of `p + 2 i` modulo `2 p` exactly when `g ≤ i`,
then the absolute values of the coordinates of `σ` have sum `p - 2 g` and make change: every
integer from `0` to that sum is the sum of some of them.

The hypothesis is what the surgery formula for correction terms says of a negative definite
filling whose correction terms are sharp, with `g` the least index at which the torsion
coefficient vanishes.

## Main statements

* `Greene.sum_natAbs_add_two_mul_eq`: the value of the sum.
* `Greene.exists_subset_sum_natAbs_eq`: the coordinates make change.
* `Greene.exists_short_iff_of_isLeast`: the hypothesis from the least norms in the classes.
-/

namespace Greene

open Finset

variable {ι : Type*} [Fintype ι]

/-- The norm of a vector with odd coordinates is at least their number, and equal to it exactly
when every coordinate is a sign. -/
theorem card_le_sum_sq_of_odd {c : ι → ℤ} (hc : ∀ i, Odd (c i)) :
    (Fintype.card ι : ℤ) ≤ ∑ i, c i ^ 2 ∧
      (∑ i, c i ^ 2 = Fintype.card ι ↔ ∀ i, c i = 1 ∨ c i = -1) := by
  have h1 : ∀ i, (1 : ℤ) ≤ c i ^ 2 := fun i => by
    have : c i ≠ 0 := fun h => by simpa [h] using hc i
    have : 0 < c i ^ 2 := by positivity
    omega
  have hcard : (Fintype.card ι : ℤ) = ∑ _i : ι, (1 : ℤ) := by simp
  refine ⟨hcard ▸ sum_le_sum fun i _ => h1 i, fun h i => ?_, fun h => ?_⟩
  · have := (sum_eq_sum_iff_of_le fun i _ => h1 i).1 (by rw [h, hcard]) i (mem_univ i)
    exact sq_eq_one_iff.1 this.symm
  · exact (sum_congr rfl fun i _ => sq_eq_one_iff.2 (h i)).trans hcard.symm

/-- If the least norm of a characteristic vector in a class is the dimension plus eight times a
natural number, the class holds a short vector exactly when that number is zero. -/
theorem exists_short_iff_of_isLeast {P : (ι → ℤ) → Prop} {t : ℕ}
    (h : IsLeast {m | ∃ c : ι → ℤ, (∀ i, Odd (c i)) ∧ P c ∧ ∑ i, c i ^ 2 = m}
      ((Fintype.card ι : ℤ) + 8 * t)) :
    (∃ c : ι → ℤ, (∀ i, c i = 1 ∨ c i = -1) ∧ P c) ↔ t = 0 := by
  obtain ⟨⟨c, hc, hP, hm⟩, hmin⟩ := h
  constructor
  · rintro ⟨d, hd, hPd⟩
    have hodd : ∀ i, Odd (d i) := fun i => by rcases hd i with h | h <;> simp [h]
    have := hmin ⟨d, hodd, hPd, rfl⟩
    rw [(card_le_sum_sq_of_odd hodd).2.2 hd] at this
    omega
  · rintro rfl
    exact ⟨c, (card_le_sum_sq_of_odd hc).2.1 (by simpa using hm), hP⟩

variable (σ : ι → ℤ)

/-- A short vector pairs with `σ` to an integer of absolute value at most the sum of the absolute
values of the coordinates. -/
theorem abs_sum_short_mul_le {c : ι → ℤ} (hc : ∀ i, c i = 1 ∨ c i = -1) :
    |∑ i, c i * σ i| ≤ ∑ i, |σ i| :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by rcases hc i with h | h <;> simp [h])

/-- The sum of the absolute values of integers is at most the sum of their squares. -/
theorem sum_abs_le_sum_sq : ∑ i, |σ i| ≤ ∑ i, σ i ^ 2 :=
  sum_le_sum fun i _ => by
    rcases eq_or_ne (σ i) 0 with h | h
    · simp [h]
    · have : 1 ≤ |σ i| := Int.one_le_abs h
      nlinarith [sq_abs (σ i)]

/-- The sum of the absolute values of integers is congruent to the sum of their squares modulo
two. -/
theorem even_sum_sq_sub_sum_abs : Even (∑ i, σ i ^ 2 - ∑ i, |σ i|) := by
  rw [← sum_sub_distrib]
  refine sum_induction _ Even (fun _ _ => Even.add) Even.zero fun i _ => ?_
  rw [Int.even_sub, Int.even_pow' two_ne_zero, even_abs]

variable {σ}

/-- The pairing of a short vector with `σ` differs from the sum of the absolute values by twice
a sum of some of them. -/
theorem exists_subset_sum_of_short [DecidableEq ι] {c : ι → ℤ} (hc : ∀ i, c i = 1 ∨ c i = -1) :
    ∃ A : Finset ι, ∑ i, c i * σ i = ∑ i, |σ i| - 2 * ∑ i ∈ A, |σ i| := by
  refine ⟨univ.filter fun i => c i * σ i < 0, ?_⟩
  rw [sum_filter, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have hd : |c i * σ i| = |σ i| := by rcases hc i with h | h <;> simp [h]
  rw [← hd]
  split_ifs with h
  · rw [abs_of_neg h]; ring
  · rw [abs_of_nonneg (not_lt.1 h)]; ring

/-- An integer in the class of `p + 2 i` modulo `2 p` and of absolute value at most `p` has
absolute value `p - 2 i`, when `2 i ≤ p`. -/
theorem abs_eq_of_modEq {p i s : ℤ} (hi : 0 ≤ i) (hip : 2 * i ≤ p) (hs : |s| ≤ p)
    (h : s ≡ p + 2 * i [ZMOD 2 * p]) : |s| = p - 2 * i := by
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.1 h
  rcases abs_le.1 hs with ⟨h1, h2⟩
  rcases eq_or_lt_of_le (show (0 : ℤ) ≤ p by omega) with hp | hp
  · subst hp
    have : s = 0 := by omega
    subst this
    simp; omega
  have hk0 : 0 ≤ k := by
    by_contra! hneg
    nlinarith
  have hk1 : k ≤ 1 := by
    by_contra! hbig
    nlinarith
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [show s = p + 2 * i by omega] at hs ⊢
    rw [abs_of_nonneg (by omega)] at hs ⊢
    omega
  · rw [show s = -(p - 2 * i) by omega, abs_neg, abs_of_nonneg (by omega)]

variable {p g : ℕ}
  (hp : ∑ i, σ i ^ 2 = (p : ℤ))
  (hshort : ∀ i : ℕ, 2 * i ≤ p →
    ((∃ c : ι → ℤ, (∀ j, c j = 1 ∨ c j = -1) ∧
      ∑ j, c j * σ j ≡ (p : ℤ) + 2 * i [ZMOD 2 * p]) ↔ g ≤ i))
include hp hshort

/-- The absolute values of the coordinates sum to `p - 2 g`. -/
theorem sum_natAbs_add_two_mul_eq : ∑ i, (σ i).natAbs + 2 * g = p := by
  have hM : ∑ i, |σ i| = ((∑ i, (σ i).natAbs : ℕ) : ℤ) := by simp
  have hle := sum_abs_le_sum_sq σ
  have hev := even_sum_sq_sub_sum_abs σ
  rw [hp] at hle hev
  obtain ⟨d, hd⟩ := hev
  lift d to ℕ using (by omega) with d
  have hdp : 2 * d ≤ p := by omega
  -- the vector of signs of the coordinates attains the sum
  have hgd : g ≤ d := by
    refine (hshort d hdp).1 ⟨fun i => if 0 ≤ σ i then -1 else 1,
      fun i => by dsimp only; split_ifs <;> simp, ?_⟩
    have hneg : ∑ i, (if 0 ≤ σ i then -1 else 1) * σ i = -∑ i, |σ i| := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.1 h)]; ring
    rw [hneg]
    exact Int.modEq_iff_dvd.2 ⟨1, by linarith⟩
  obtain ⟨c, hc, hcg⟩ := (hshort g (by omega)).2 le_rfl
  have hb := abs_sum_short_mul_le σ hc
  have he := abs_eq_of_modEq (by positivity) (by omega) (hb.trans hle) hcg
  omega

/-- The absolute values of the coordinates make change: each natural number up to their sum is
the sum of some of them. -/
theorem exists_subset_sum_natAbs_eq [DecidableEq ι] {k : ℕ} (hk : k ≤ ∑ i, (σ i).natAbs) :
    ∃ A : Finset ι, ∑ i ∈ A, (σ i).natAbs = k := by
  have hsum := sum_natAbs_add_two_mul_eq hp hshort
  set m := ∑ i, (σ i).natAbs with hm
  have hM : ∑ i, |σ i| = (m : ℤ) := by simp [hm]
  -- the lower half of the interval is attained, and complements give the upper half
  suffices hlow : ∀ k : ℕ, 2 * k ≤ m → ∃ A : Finset ι, ∑ i ∈ A, (σ i).natAbs = k by
    rcases le_total (2 * k) m with h | h
    · exact hlow k h
    · obtain ⟨A, hA⟩ := hlow (m - k) (by omega)
      have hAc := sum_compl_add_sum A fun i => (σ i).natAbs
      exact ⟨Aᶜ, by omega⟩
  intro k hk2
  obtain ⟨c, hc, hcg⟩ := (hshort (g + k) (by omega)).2 (Nat.le_add_right g k)
  have hb := abs_sum_short_mul_le σ hc
  have hle := sum_abs_le_sum_sq σ
  rw [hp] at hle
  have he := abs_eq_of_modEq (by positivity) (by omega) (hb.trans hle) hcg
  obtain ⟨A, hA⟩ := exists_subset_sum_of_short (σ := σ) hc
  have hA' : ∑ i ∈ A, |σ i| = ((∑ i ∈ A, (σ i).natAbs : ℕ) : ℤ) := by simp
  have hAc := sum_compl_add_sum A fun i => (σ i).natAbs
  rcases abs_choice (∑ j, c j * σ j) with h | h
  · exact ⟨A, by omega⟩
  · exact ⟨Aᶜ, by omega⟩

end Greene
