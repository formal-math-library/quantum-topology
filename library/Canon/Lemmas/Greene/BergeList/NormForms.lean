import Canon.Lemmas.Greene.BergeList
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs

/-!
# Types VII and VIII through the norm forms

A pair `(p, k)` of type VII is given by a primitive vector `(x, y)` with `x² + x y + y² = p` and
`x ≡ k y`, a pair of type VIII by one with `x² + x y - y² = p` and `x + k y ≡ 0`.  These two forms
are the Seifert forms of the fibres of the trefoil and of the figure eight knot, on which the
knots of the two types lie.  The proof is a descent: the quotient of the norm of `k ± τ` by `p`
is smaller than `p`.

## Main statements

* `Greene.IsBergeVII.exists_form`, `Greene.IsBergeVIII.exists_form`.
-/

namespace Greene

/-- Every residue class has a representative at most half the modulus in absolute value. -/
theorem exists_small_representative (p k : ℤ) (hp : p ≠ 0) :
    ∃ k₀ : ℤ, p ∣ k - k₀ ∧ 2 * |k₀| ≤ |p| := by
  have hP : 0 < |p| := abs_pos.2 hp
  have hd : p ∣ k - k % |p| :=
    (dvd_abs p p).2 dvd_rfl |>.trans Int.dvd_self_sub_emod
  have h0 := Int.emod_nonneg k hP.ne'
  have h1 := Int.emod_lt_of_pos k hP
  by_cases h : 2 * (k % |p|) ≤ |p|
  · exact ⟨k % |p|, hd, by rwa [abs_of_nonneg h0]⟩
  · refine ⟨k % |p| - |p|, ?_, by rw [abs_of_nonpos (by linarith)]; linarith⟩
    rw [← sub_add]
    exact dvd_add hd ((dvd_abs p p).2 dvd_rfl)

/-- The descent for type VII. -/
theorem exists_form_VII_aux :
    ∀ (N : ℕ) (p k : ℤ), p.natAbs = N → 0 < p → p ∣ k ^ 2 + k + 1 →
      ∃ x y : ℤ, x ^ 2 + x * y + y ^ 2 = p ∧ IsCoprime x y ∧ p ∣ x - k * y := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p k hN hp hk
    rcases (show p = 1 ∨ 2 ≤ p by omega) with rfl | hp2
    · exact ⟨1, 0, by ring, isCoprime_one_left, one_dvd _⟩
    · obtain ⟨k₀, ⟨j, hj⟩, hsmall⟩ := exists_small_representative p k hp.ne'
      rw [abs_of_pos hp] at hsmall
      obtain ⟨e, he⟩ := hk
      have hk0 : k = k₀ + p * j := by linarith
      obtain ⟨m, hm⟩ : p ∣ k₀ ^ 2 + k₀ + 1 :=
        ⟨e - j * (2 * k₀ + p * j) - j, by subst hk0; linear_combination he⟩
      have h4 : 0 < k₀ ^ 2 + k₀ + 1 := by nlinarith [sq_nonneg (2 * k₀ + 1)]
      have hm0 : 0 < m := by nlinarith
      have hmp : m < p := by nlinarith [abs_nonneg k₀, le_abs_self k₀, sq_abs k₀]
      obtain ⟨x, y, hN', -, t, ht⟩ :=
        ih m.natAbs (by omega) m k₀ rfl hm0 ⟨p, by linarith⟩
      have h1 : t * (x + y) + (y * p + k₀ * t) * y = 1 := by
        apply mul_left_cancel₀ hm0.ne'
        linear_combination hN' - (x + y + k₀ * y) * ht - y ^ 2 * hm
      refine ⟨y * p + k₀ * t, t, ?_, ⟨y, x + y, by linear_combination h1⟩,
        ⟨y - j * t, by subst hk0; ring⟩⟩
      apply mul_left_cancel₀ hm0.ne'
      linear_combination p * hN' - p * (x + y + k₀ * y + m * t) * ht + (m * t ^ 2 - p * y ^ 2) * hm

/-- A pair of type VII comes from a primitive vector of norm `p` for `x² + x y + y²`. -/
theorem IsBergeVII.exists_form {p k : ℤ} (h : IsBergeVII p k) (hp : 0 < p) :
    ∃ x y : ℤ, x ^ 2 + x * y + y ^ 2 = p ∧ IsCoprime x y ∧ p ∣ x - k * y :=
  exists_form_VII_aux p.natAbs p k rfl hp h

/-- The descent for type VIII. -/
theorem exists_form_VIII_aux :
    ∀ (N : ℕ) (p k : ℤ), p.natAbs = N → p ≠ 0 → p ∣ k ^ 2 - k - 1 →
      ∃ x y : ℤ, x ^ 2 + x * y - y ^ 2 = p ∧ IsCoprime x y ∧ p ∣ x + k * y := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p k hN hp hk
    rcases (show p = 1 ∨ p = -1 ∨ 2 ≤ |p| by rw [Int.abs_eq_natAbs]; omega) with
      rfl | rfl | hp2
    · exact ⟨1, 0, by ring, isCoprime_one_left, one_dvd _⟩
    · exact ⟨0, 1, by ring, isCoprime_one_right, neg_dvd.2 (one_dvd _)⟩
    · obtain ⟨k₀, ⟨j, hj⟩, hsmall⟩ := exists_small_representative p k hp
      obtain ⟨e, he⟩ := hk
      have hk0 : k = k₀ + p * j := by linarith
      obtain ⟨m, hm⟩ : p ∣ k₀ ^ 2 - k₀ - 1 :=
        ⟨e - j * (2 * k₀ + p * j) + j, by subst hk0; linear_combination he⟩
      have hm0 : m ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hm
        rcases (show k₀ ≤ -1 ∨ k₀ = 0 ∨ k₀ = 1 ∨ 2 ≤ k₀ by omega) with h | h | h | h
        · nlinarith
        · subst h; norm_num at hm
        · subst h; norm_num at hm
        · nlinarith
      have hmp : |m| < |p| := by
        have hb : |k₀ ^ 2 - k₀ - 1| < |p| * |p| := by
          rw [abs_lt]
          constructor <;>
            nlinarith [abs_nonneg k₀, le_abs_self k₀, neg_abs_le k₀, sq_abs k₀]
        rw [hm, abs_mul] at hb
        exact lt_of_mul_lt_mul_left hb (abs_nonneg p)
      obtain ⟨x, y, hN', -, t, ht⟩ := ih m.natAbs
        (by rw [← hN]; rw [← Int.natCast_natAbs, ← Int.natCast_natAbs] at hmp; exact_mod_cast hmp)
        m k₀ rfl hm0 ⟨p, by linarith⟩
      have h1 : -t * (x + y) + (k₀ * t - y * p) * y = -1 := by
        apply mul_left_cancel₀ hm0
        linear_combination (x + y - k₀ * y) * ht - hN' + y ^ 2 * hm
      refine ⟨k₀ * t - y * p, -t, ?_, ⟨-y, -(x + y), by linear_combination -h1⟩,
        ⟨-y - j * t, by subst hk0; ring⟩⟩
      apply mul_left_cancel₀ hm0
      linear_combination p * hN' - p * (x + y - k₀ * y + m * t) * ht + (m * t ^ 2 - p * y ^ 2) * hm

/-- A pair of type VIII comes from a primitive vector of norm `p` for `x² + x y - y²`. -/
theorem IsBergeVIII.exists_form {p k : ℤ} (h : IsBergeVIII p k) (hp : p ≠ 0) :
    ∃ x y : ℤ, x ^ 2 + x * y - y ^ 2 = p ∧ IsCoprime x y ∧ p ∣ x + k * y :=
  exists_form_VIII_aux p.natAbs p k rfl hp h

end Greene
