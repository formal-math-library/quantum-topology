/-
The signs of the numbers `u √2 + v √3 + w`.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Numbers `u √2 + v √3 + w`

For integers `u`, `v`, `w` such a number is zero only if all three are, and rational bounds of
the two roots decide its sign.

## Main definitions

* `HigherFusion.WalkerWang.quadSign`: the sign of such a number.
-/

namespace HigherFusion.WalkerWang

/-- Three decimals of the two roots. -/
theorem sqrt_two_three_bounds :
    (1.414 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 1.415 ∧ (1.732 : ℝ) < Real.sqrt 3 ∧
      Real.sqrt 3 < 1.733 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num),
    (Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- The number `u √2 + v √3 + w`. -/
noncomputable def quadValue (q : ℤ × ℤ × ℤ) : ℝ :=
  q.1 * Real.sqrt 2 + q.2.1 * Real.sqrt 3 + q.2.2

/-- A thousand times a lower bound of `u √2 + v √3 + w`. -/
def quadLower (q : ℤ × ℤ × ℤ) : ℤ :=
  (if 0 ≤ q.1 then q.1 * 1414 else q.1 * 1415) +
    (if 0 ≤ q.2.1 then q.2.1 * 1732 else q.2.1 * 1733) + q.2.2 * 1000

/-- A thousand times an upper bound of `u √2 + v √3 + w`. -/
def quadUpper (q : ℤ × ℤ × ℤ) : ℤ :=
  (if 0 ≤ q.1 then q.1 * 1415 else q.1 * 1414) +
    (if 0 ≤ q.2.1 then q.2.1 * 1733 else q.2.1 * 1732) + q.2.2 * 1000

/-- The sign of `u √2 + v √3 + w` as far as the bounds show it. -/
def quadSign (q : ℤ × ℤ × ℤ) : ℤ :=
  if 0 < quadLower q then 1 else if quadUpper q < 0 then -1 else 0

/-- The bounds show the sign. -/
def QuadDecided (q : ℤ × ℤ × ℤ) : Prop := quadSign q ≠ 0 ∨ q = 0

instance instDecidableQuadDecided (q : ℤ × ℤ × ℤ) : Decidable (QuadDecided q) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The two bounds. -/
theorem quad_bounds (q : ℤ × ℤ × ℤ) :
    (quadLower q : ℝ) ≤ 1000 * quadValue q ∧ 1000 * quadValue q ≤ quadUpper q := by
  obtain ⟨h2, h2', h3, h3'⟩ := sqrt_two_three_bounds
  obtain ⟨u, v, w⟩ := q
  unfold quadLower quadUpper quadValue
  by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v <;> simp only [hu, hv, if_true, if_false] <;>
    push_cast <;>
    simp only [not_le, ← Int.cast_nonneg_iff (R := ℝ)] at hu hv <;>
    constructor <;> nlinarith [h2, h2', h3, h3']

/-- Where the bounds show the sign it is the sign. -/
theorem quadSign_spec {q : ℤ × ℤ × ℤ} (h : QuadDecided q) :
    quadSign q = 1 ∧ 0 < quadValue q ∨ quadSign q = -1 ∧ quadValue q < 0 ∨
      quadSign q = 0 ∧ quadValue q = 0 := by
  obtain ⟨hl, hu⟩ := quad_bounds q
  rcases h with h | rfl
  · unfold quadSign at h ⊢
    split_ifs at h ⊢ with h₁ h₂
    · exact Or.inl ⟨rfl, by have : (0 : ℝ) < quadLower q := Int.cast_pos.2 h₁; linarith⟩
    · exact Or.inr (Or.inl ⟨rfl, by
        have : (quadUpper q : ℝ) < 0 := Int.cast_lt_zero.2 h₂; linarith⟩)
    · exact absurd rfl h
  · exact Or.inr (Or.inr ⟨rfl, by simp [quadValue]⟩)

/-- A decided number is positive exactly when its sign is one. -/
theorem quadValue_pos_iff {q : ℤ × ℤ × ℤ} (h : QuadDecided q) :
    0 < quadValue q ↔ quadSign q = 1 := by
  rcases quadSign_spec h with ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩
  · simp [hs, hv]
  · simp [hs, hv.le]
  · simp [hs, hv]

/-- A product of decided numbers is positive exactly when the product of their signs is one. -/
theorem quadValue_mul_pos_iff {q r : ℤ × ℤ × ℤ} (hq : QuadDecided q) (hr : QuadDecided r) :
    0 < quadValue q * quadValue r ↔ quadSign q * quadSign r = 1 := by
  rcases quadSign_spec hq with ⟨hs, hv⟩ | ⟨hs, hv⟩ | ⟨hs, hv⟩ <;>
    rcases quadSign_spec hr with ⟨ht, hw⟩ | ⟨ht, hw⟩ | ⟨ht, hw⟩ <;> simp [hs, ht] <;> nlinarith

/-- If `a √2 + b √3 = c` for integers then all three are zero. -/
theorem quadValue_eq_zero_aux (a b c : ℤ) (h : (a : ℝ) * Real.sqrt 2 + b * Real.sqrt 3 = c) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h6 : Irrational (Real.sqrt 6) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, irrational_sqrt_natCast_iff]
    rintro ⟨r, hr⟩
    rcases Nat.lt_or_ge r 3 with h3 | h3
    · interval_cases r <;> omega
    · nlinarith
  have h3 : Irrational (Real.sqrt 3) := by
    simpa using (Nat.prime_three).irrational_sqrt
  have h2 : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have e2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have e3 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have e6 : Real.sqrt 2 * Real.sqrt 3 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have hsq : ((2 * a * b : ℤ) : ℝ) * Real.sqrt 6 = ((c ^ 2 - 2 * a ^ 2 - 3 * b ^ 2 : ℤ) : ℝ) := by
    rw [← e6]
    push_cast
    linear_combination ((a : ℝ) * Real.sqrt 2 + b * Real.sqrt 3 + c) * h -
      (a : ℝ) ^ 2 * e2 - (b : ℝ) ^ 2 * e3
  have hab : a * b = 0 := by
    by_contra hne
    exact (h6.intCast_mul (m := 2 * a * b) (by
      intro h0; exact hne (by linarith))).ne_int _ hsq
  rcases mul_eq_zero.1 hab with rfl | rfl
  · have hb : b = 0 := by
      by_contra hb
      exact (h3.intCast_mul (m := b) hb).ne_int c (by simpa using h)
    subst hb
    exact ⟨rfl, rfl, by exact_mod_cast (by simpa using h.symm : (c : ℝ) = 0)⟩
  · have ha : a = 0 := by
      by_contra ha
      exact (h2.intCast_mul (m := a) ha).ne_int c (by simpa using h)
    subst ha
    exact ⟨rfl, rfl, by exact_mod_cast (by simpa using h.symm : (c : ℝ) = 0)⟩

/-- No nonzero integer vector is orthogonal to `(√2, √3, s)` for a sign `s`. -/
theorem sum_sqrt_two_three_ne_zero {s : ℤ} (hs : s ≠ 0) (v : Fin 3 → ℤ) (hv : v ≠ 0) :
    ∑ i, (v i : ℝ) * ![Real.sqrt 2, Real.sqrt 3, (s : ℝ)] i ≠ 0 := by
  intro h
  have := quadValue_eq_zero_aux (v 0) (v 1) (-(v 2 * s)) (by
    simp [Fin.sum_univ_three] at h
    push_cast
    linarith)
  exact hv (funext fun i => by fin_cases i <;> simp_all)

end HigherFusion.WalkerWang
