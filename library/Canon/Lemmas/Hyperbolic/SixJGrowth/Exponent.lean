import Canon.Lemmas.Hyperbolic.SixJGrowth.BlockBound
import Canon.Lemmas.VolumeConjecture.OddRootFactorial

/-!
# The exponent of a summand of a quantum `6j`-symbol at an odd root of unity

A summand of the sum defining a quantum `6j`-symbol at `e^{2πi/r}`, multiplied by the four
triangle coefficients, has the logarithm `sixJExponent r T Q z`, with the four face sums `T` and
the three sums `Q` over opposite pairs.  The seven differences `z - Tᵢ`, `Qⱼ - z` and `r - z`
give eight angles of total `2π`, and so the exponent is at most
`(r/2π) 8 Λ(π/4) + O(log r)`.
-/

open Real

namespace VolumeConjecture

/-- The logarithm of the absolute value of the summand `z`, times the triangle coefficients. -/
noncomputable def sixJExponent (r : ℕ) (T : Fin 4 → ℕ) (Q : Fin 3 → ℕ) (z : ℕ) : ℝ :=
  oddRootLogFactorial r (z + 1) - ∑ i, oddRootLogFactorial r (z - T i) -
    ∑ j, oddRootLogFactorial r (Q j - z) + (∑ i, ∑ j, oddRootLogFactorial r (Q j - T i)) / 2 -
      (∑ i, oddRootLogFactorial r (T i + 1)) / 2

/-- **The exponent of a summand**: at most `(r/2π) v₈ + 515 log r`. -/
theorem sixJExponent_le {r : ℕ} (hr : Odd r) (hr3 : 3 ≤ r) {T : Fin 4 → ℕ} {Q : Fin 3 → ℕ}
    {z : ℕ} (hTz : ∀ i, T i ≤ z) (hzQ : ∀ j, z ≤ Q j) (hz : z + 1 < r)
    (hsum : T 0 + T 1 + T 2 + T 3 = Q 0 + Q 1 + Q 2) (hT : ∀ i, T i + 2 ≤ r)
    (hQT : ∀ i j, Q j < r + T i) :
    sixJExponent r T Q z ≤
      r / (2 * π) * (8 * Hyperbolic.lobachevsky (π / 4)) + 515 * log r := by
  have hpi := pi_pos
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr3
  set c : ℝ := r / (2 * π)
  set h : ℝ := 2 * π / r with hh
  set B : ℝ := log r
  have hrh : (r : ℝ) * h = 2 * π := by rw [hh]; field_simp
  have hlog : 0 ≤ B := log_natCast_nonneg r
  have est : ∀ n, n < r →
      |oddRootLogFactorial r n + c * Hyperbolic.lobachevsky ((n : ℝ) * h)| ≤ 32 * B :=
    fun n hn => abs_oddRootLogFactorial_add_le hr hr3 hn
  have succ : ∀ n, n + 1 < r →
      |oddRootLogFactorial r (n + 1) + c * Hyperbolic.lobachevsky ((n : ℝ) * h)| ≤ 33 * B := by
    intro n hn
    have e1 := est n (by omega)
    have e2 := abs_log_abs_two_mul_sin_odd_le hr (Nat.succ_pos n) hn
    push_cast at e2
    have e3 : oddRootLogFactorial r (n + 1) =
        oddRootLogFactorial r n + log |2 * sin (((n : ℝ) + 1) * h)| := by
      rw [oddRootLogFactorial, Finset.sum_range_succ]
      rfl
    rw [abs_le] at e1 e2 ⊢
    rw [e3]
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  have hcast : ∀ {m n : ℕ}, m ≤ n → (((n - m : ℕ) : ℝ)) * h = (n : ℝ) * h - (m : ℝ) * h :=
    fun {m n} hmn => by rw [Nat.cast_sub hmn, sub_mul]
  -- the eight angles
  set a : Fin 4 → ℝ := fun i => ((z - T i : ℕ) : ℝ) * h with ha
  set b : Fin 4 → ℝ := ![((Q 0 - z : ℕ) : ℝ) * h, ((Q 1 - z : ℕ) : ℝ) * h,
    ((Q 2 - z : ℕ) : ℝ) * h, ((r - z : ℕ) : ℝ) * h] with hb
  have hh0 : 0 ≤ h := by positivity
  have hb0 : ∀ j, 0 ≤ b j := fun j => by
    fin_cases j <;> simp [hb] <;> exact mul_nonneg (Nat.cast_nonneg _) hh0
  have hsum' : ((T 0 : ℝ) + T 1 + T 2 + T 3) * h = ((Q 0 : ℝ) + Q 1 + Q 2) * h :=
    congrArg (· * h) (by exact_mod_cast hsum)
  have htot : ∑ i, a i + ∑ j, b j = 2 * π := by
    rw [Fin.sum_univ_four, Fin.sum_univ_four]
    simp [ha, hb, hcast (hTz _), hcast (hzQ _), hcast (show z ≤ r by omega), hrh]
    linarith
  have hW := Hyperbolic.sum_lobachevsky_sub_half_sum_le a b (fun i => by positivity) hb0 htot
  have hadd : ∀ i j, ((z - T i : ℕ) : ℝ) * h + ((Q j - z : ℕ) : ℝ) * h =
      ((Q j - T i : ℕ) : ℝ) * h := fun i j => by
    rw [hcast (hTz i), hcast (hzQ j), hcast ((hTz i).trans (hzQ j))]
    ring
  have hlast : ∀ i, Hyperbolic.lobachevsky (((z - T i : ℕ) : ℝ) * h + ((r - z : ℕ) : ℝ) * h) =
      -Hyperbolic.lobachevsky ((T i : ℝ) * h) := fun i => by
    rw [hcast (hTz i), hcast (show z ≤ r by omega), hrh,
      show (z : ℝ) * h - T i * h + (2 * π - z * h) = -(T i * h) + π + π by ring,
      Hyperbolic.lobachevsky_add_pi, Hyperbolic.lobachevsky_add_pi, Hyperbolic.lobachevsky_neg]
  have hz' : Hyperbolic.lobachevsky (((r - z : ℕ) : ℝ) * h) =
      -Hyperbolic.lobachevsky ((z : ℝ) * h) := by
    rw [hcast (show z ≤ r by omega), hrh, show 2 * π - (z : ℝ) * h = -(z * h) + π + π by ring,
      Hyperbolic.lobachevsky_add_pi, Hyperbolic.lobachevsky_add_pi, Hyperbolic.lobachevsky_neg]
  simp only [Fin.sum_univ_four, ha, hb, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, hadd, hlast, hz'] at hW
  have hcW := mul_le_mul_of_nonneg_left hW (show 0 ≤ c by positivity)
  have u0 := (abs_le.1 (succ z hz)).2
  have ua : ∀ i, -(32 * B) ≤ oddRootLogFactorial r (z - T i) +
      c * Hyperbolic.lobachevsky (((z - T i : ℕ) : ℝ) * h) := fun i =>
    (abs_le.1 (est _ (by omega))).1
  have ub : ∀ j, -(32 * B) ≤ oddRootLogFactorial r (Q j - z) +
      c * Hyperbolic.lobachevsky (((Q j - z : ℕ) : ℝ) * h) := fun j =>
    (abs_le.1 (est _ (by have := hQT 0 j; have := hTz 0; omega))).1
  have uc : ∀ i j, oddRootLogFactorial r (Q j - T i) +
      c * Hyperbolic.lobachevsky (((Q j - T i : ℕ) : ℝ) * h) ≤ 32 * B := fun i j =>
    (abs_le.1 (est _ (by have := hQT i j; have := hT i; omega))).2
  have ud : ∀ i, -(33 * B) ≤ oddRootLogFactorial r (T i + 1) +
      c * Hyperbolic.lobachevsky ((T i : ℝ) * h) := fun i =>
    (abs_le.1 (succ _ (by have := hT i; omega))).1
  simp only [sixJExponent, Fin.sum_univ_four, Fin.sum_univ_three]
  linarith [ua 0, ua 1, ua 2, ua 3, ub 0, ub 1, ub 2, uc 0 0, uc 0 1, uc 0 2, uc 1 0, uc 1 1,
    uc 1 2, uc 2 0, uc 2 1, uc 2 2, uc 3 0, uc 3 1, uc 3 2, ud 0, ud 1, ud 2, ud 3]

end VolumeConjecture
