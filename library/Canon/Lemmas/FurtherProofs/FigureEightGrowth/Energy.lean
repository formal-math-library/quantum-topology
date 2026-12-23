import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Energy inequalities for linear recursions of order two

A solution of the recursion `(p₊ - K₊ p) / σ₊ = (K p - p₋) / σ` turns in every step by the angle
with cosine `K` in the plane with coordinates `p` and `v = (p₊ - K p) / σ`, where the energy
`v ^ 2 + D p ^ 2` with `K ^ 2 + σ ^ 2 D = 1` is preserved.  This file collects the algebraic
inequalities that control one step when the coefficients vary and the recursion has a small error,
and three elementary bounds for sequences with controlled slopes.

## Main results

* `FurtherProofs.FigureEight.energy_transfer`: the energy identity.
* `FurtherProofs.FigureEight.sonin_step`: the amplitude does not increase (Sonin).
* `FurtherProofs.FigureEight.lyapunov_step`: the growth of the energy near a turning point.
* `FurtherProofs.FigureEight.quadratic_growth`: growth of a convex sequence.
* `FurtherProofs.FigureEight.slope_le`: a bound for the slope of a bounded sequence.
* `FurtherProofs.FigureEight.slow_descent`: a sequence stays near its maximum.
-/

namespace FurtherProofs.FigureEight

/-- The energy is the same before and after a turn. -/
theorem energy_transfer {K σ D p q : ℝ} (hσ : σ ≠ 0) (h : K ^ 2 + σ ^ 2 * D = 1) :
    ((q - K * p) / σ) ^ 2 + D * p ^ 2 = ((K * q - p) / σ) ^ 2 + D * q ^ 2 := by
  field_simp
  linear_combination (p ^ 2 - q ^ 2) * h

/-- The product of the two coordinates before a turn, in the coordinates after it. -/
theorem product_transfer {K σ D p q : ℝ} (hσ : σ ≠ 0) (h : K ^ 2 + σ ^ 2 * D = 1) :
    p * ((q - K * p) / σ) = K * σ * (D * q ^ 2 - ((K * q - p) / σ) ^ 2) +
      (1 - 2 * σ ^ 2 * D) * (q * ((K * q - p) / σ)) := by
  obtain ⟨v, hv⟩ : ∃ v, (K * q - p) / σ = v := ⟨_, rfl⟩
  have hp : p = K * q - σ * v := by rw [← hv]; field_simp; ring
  have hw : (q - K * p) / σ = σ * D * q + K * v := by
    rw [div_eq_iff hσ, hp]
    linear_combination (-q) * h
  rw [hv, hw, hp]
  linear_combination (q * v) * h

/-- **Sonin's inequality** with an error: when the stiffness `D` increases, the square of the
amplitude does not increase by more than the square of the error over the increase. -/
theorem sonin_step {D D' q v η : ℝ} (h0 : 0 < D) (h1 : D < D') :
    ((v + η) ^ 2 + D' * q ^ 2) / D' ≤ (v ^ 2 + D * q ^ 2) / D + η ^ 2 / (D' - D) := by
  have h2 : 0 < D' := h0.trans h1
  have h3 : 0 < D' - D := sub_pos.2 h1
  have h4 : (v + η) ^ 2 / D' ≤ v ^ 2 / D + η ^ 2 / (D' - D) := by
    rw [div_add_div _ _ h0.ne' h3.ne', div_le_div_iff₀ h2 (mul_pos h0 h3)]
    nlinarith [sq_nonneg (v * (D' - D) - η * D)]
  rw [add_div, add_div, mul_div_cancel_left₀ _ h2.ne', mul_div_cancel_left₀ _ h0.ne']
  linarith

/-- A quadratic form with a small mixed coefficient is nonnegative. -/
theorem quadratic_nonneg {α β c q v : ℝ} (hα : 0 < α) (h : c ^ 2 ≤ α * β) :
    0 ≤ (α * q ^ 2 + β * v ^ 2) / 2 + c * (q * v) := by
  have h1 : 0 ≤ 2 * α * ((α * q ^ 2 + β * v ^ 2) / 2 + c * (q * v)) := by
    nlinarith [sq_nonneg (α * q + c * v), mul_nonneg (sub_nonneg.2 h) (sq_nonneg v)]
  exact nonneg_of_mul_nonneg_right h1 (by positivity)

/-- The inequality of the arithmetic and geometric means with a weight. -/
theorem two_mul_le_add_div {β x y : ℝ} (hβ : 0 < β) : 2 * (x * y) ≤ β * x ^ 2 + y ^ 2 / β := by
  have h : 0 ≤ (β * x - y) ^ 2 / β := by positivity
  have e : (β * x - y) ^ 2 / β = β * x ^ 2 - 2 * (x * y) + y ^ 2 / β := by
    field_simp; ring
  linarith

/-- The mixed coefficient in `lyapunov_step` is small. -/
theorem cross_sq_le {i j D s : ℝ} (i0 : 0 < i) (i1 : i ≤ 1 / 50)
    (ji : j ≤ i) (ij : i - j ≤ i ^ 2) (hD : 100 * i ^ 2 ≤ D) (hD1 : D ≤ 1 / 100) (hs : 0 ≤ s)
    (hs1 : s ≤ 76 / 100) :
    ((1 + 3 / 4 * i) * (13 / 20 * i) * (1 - 2 * s * D) - 13 / 20 * j) ^ 2 ≤
      17 / 100 * D * i * (17 / 100 * i) := by
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  obtain ⟨c, hc⟩ : ∃ c, c = (1 + 3 / 4 * i) * (13 / 20 * i) * (1 - 2 * s * D) - 13 / 20 * j :=
    ⟨_, rfl⟩
  rw [← hc]
  have hc1 : c ≤ 114 / 100 * i ^ 2 := by
    have h1 : 0 ≤ (1 + 3 / 4 * i) * (13 / 20 * i) * (2 * s * D) := by positivity
    nlinarith
  have hc2 : -c ≤ 102 / 100 * (i * D) := by
    have h1 : (1 + 3 / 4 * i) * (13 / 20 * i) * (2 * s * D) ≤
        (1 + 3 / 4 * (1 / 50)) * (13 / 20 * i) * (2 * (76 / 100) * D) := by gcongr
    nlinarith [mul_pos i0 D0]
  have h1 : c ^ 2 ≤ (114 / 100 * i ^ 2) ^ 2 + (102 / 100 * (i * D)) ^ 2 := by
    rcases le_total 0 c with h | h
    · exact (pow_le_pow_left₀ h hc1 2).trans (le_add_of_nonneg_right (sq_nonneg _))
    · rw [← neg_sq]
      exact (pow_le_pow_left₀ (neg_nonneg.2 h) hc2 2).trans (le_add_of_nonneg_left (sq_nonneg _))
  have h2 : i ^ 2 * i ^ 2 ≤ i ^ 2 * (D / 100) := by
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg i)
    linarith
  have h3 : i ^ 2 * (D * D) ≤ i ^ 2 * (D * (1 / 100)) := by gcongr
  nlinarith

/-- The error terms in `lyapunov_step` are absorbed. -/
theorem error_le {i j D q v η κ : ℝ} (i0 : 0 < i) (i1 : i ≤ 1 / 50) (j0 : 0 ≤ j)
    (ji : j ≤ i) (hD : 100 * i ^ 2 ≤ D) (hκ : 100 * η ^ 2 ≤ κ * i ^ 2) :
    2 * (v * η) + η ^ 2 + 13 / 20 * j * (q * η) ≤
      (17 / 100 * D * i * q ^ 2 + 17 / 100 * i * v ^ 2) / 2 + 3 / 4 * i * κ := by
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have q2 := two_mul_le_add_div (x := v) (y := η) (by positivity : 0 < 17 / 200 * i)
  have q3 := two_mul_le_add_div (x := q) (y := 13 / 40 * j * η)
    (by positivity : 0 < 17 / 200 * D * i)
  have q5 : (13 / 40 * j * η) ^ 2 / (17 / 200 * D * i) ≤ η ^ 2 / i := by
    rw [div_le_div_iff₀ (by positivity) i0]
    have h1 : j ^ 2 ≤ i ^ 2 := pow_le_pow_left₀ j0 ji 2
    have h2 : 169 / 1600 * j ^ 2 * (η ^ 2 * i) ≤ 169 / 1600 * i ^ 2 * (η ^ 2 * i) := by gcongr
    have h3 : η ^ 2 * (17 / 200 * (100 * i ^ 2) * i) ≤ η ^ 2 * (17 / 200 * D * i) := by gcongr
    nlinarith [mul_nonneg (sq_nonneg η) (pow_pos i0 3).le]
  have q6 : 75 * (η ^ 2 / i) ≤ 3 / 4 * i * κ := by
    rw [mul_div_assoc', div_le_iff₀ i0]
    nlinarith
  have q7 : η ^ 2 ≤ η ^ 2 / i := by
    rw [le_div_iff₀ i0]
    nlinarith [sq_nonneg η]
  have q8 : η ^ 2 / (17 / 200 * i) = 200 / 17 * (η ^ 2 / i) := by field_simp
  rw [q8] at q2
  have q9 : 0 ≤ η ^ 2 / i := by positivity
  nlinarith

/-- **The energy near a turning point.**  In the `m`-th step after a turning point, with `i = 1/m`,
the stiffness grows by the factor `1 + i`.  The energy, corrected by the product of the
coordinates, grows at most by the factor `1 + 3 i / 4`, because the energy oscillates between its
two terms. -/
theorem lyapunov_step {i j D D' P s q v η κ : ℝ} (i0 : 0 < i) (i1 : i ≤ 1 / 50) (j0 : 0 ≤ j)
    (ji : j ≤ i) (ij : i - j ≤ i ^ 2) (hD : 100 * i ^ 2 ≤ D) (hD1 : D ≤ 1 / 100)
    (hP : 4 / 5 ≤ P) (hP1 : P ≤ 87 / 100) (hs : 0 ≤ s) (hs1 : s ≤ 76 / 100)
    (hd : D' - D ≤ 11 / 10 * D * i) (hκ : 100 * η ^ 2 ≤ κ * i ^ 2) :
    (v + η) ^ 2 + D' * q ^ 2 + 13 / 20 * j * (q * (v + η)) + κ ≤
      (1 + 3 / 4 * i) * (v ^ 2 + D * q ^ 2 +
        13 / 20 * i * (P * (D * q ^ 2 - v ^ 2) + (1 - 2 * s * D) * (q * v)) + κ) := by
  have D0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hα : 17 / 100 * D * i ≤ (1 + 3 / 4 * i) * (D * (1 + 13 / 20 * i * P)) - D' := by
    have h1 : 0 ≤ D * i * (P - 4 / 5) := by
      have := sub_nonneg.2 hP
      positivity
    have h2 : 0 ≤ D * i ^ 2 * P := by
      have : 0 ≤ P := by linarith
      positivity
    nlinarith
  have hβ : 17 / 100 * i ≤ (1 + 3 / 4 * i) * (1 - 13 / 20 * i * P) - 1 := by
    have h1 : 0 ≤ i * (87 / 100 - P) := mul_nonneg i0.le (sub_nonneg.2 hP1)
    have h2 : i * (i * P) ≤ i * (1 / 50) := by
      refine mul_le_mul_of_nonneg_left ?_ i0.le
      nlinarith
    nlinarith
  have q1 := quadratic_nonneg (q := q) (v := v) (by positivity : 0 < 17 / 100 * D * i)
    (cross_sq_le i0 i1 ji ij hD hD1 hs hs1)
  have q2 := error_le (q := q) (v := v) i0 i1 j0 ji hD hκ
  have q8 := mul_nonneg (sub_nonneg.2 hα) (sq_nonneg q)
  have q9 := mul_nonneg (sub_nonneg.2 hβ) (sq_nonneg v)
  linarith

/-- A convex sequence with nonnegative first slope grows quadratically. -/
theorem quadratic_growth {a b s : ℕ → ℝ} {h : ℕ} {q e : ℝ}
    (ha : ∀ i < h, a (i + 1) = a i + s i * b i) (hs : ∀ i < h, 1 / 2 ≤ s i)
    (hb : ∀ i < h, 0 ≤ a (i + 1) → b i + q * a (i + 1) - e ≤ b (i + 1)) (a0 : 0 ≤ a 0)
    (b0 : 0 ≤ b 0) (hq : 0 ≤ q) (he : 2 * e ≤ q * a 0) {i : ℕ} (hi : i ≤ h) :
    a 0 + q * a 0 * (i * (i - 1)) / 8 ≤ a i ∧ i * (q * a 0) / 2 ≤ b i := by
  induction i with
  | zero => simp [b0]
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hqa : 0 ≤ q * a 0 := mul_nonneg hq a0
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have hb0 : 0 ≤ b i := le_trans (by positivity) h2
    have h3 : a i + 1 / 2 * b i ≤ a (i + 1) := by
      rw [ha i (by omega)]
      have := mul_le_mul_of_nonneg_right (hs i (by omega)) hb0
      linarith
    have h4 : a 0 + q * a 0 * ((i + 1 : ℕ) * ((i + 1 : ℕ) - 1)) / 8 ≤ a (i + 1) := by
      push_cast
      nlinarith
    have h5 : a 0 ≤ a (i + 1) := by
      refine le_trans ?_ h4
      push_cast
      have : 0 ≤ q * a 0 * (((i : ℝ) + 1) * ((i : ℝ) + 1 - 1)) / 8 := by
        rw [add_sub_cancel_right]; positivity
      linarith
    refine ⟨h4, ?_⟩
    have h6 := hb i (by omega) (a0.trans h5)
    have h7 := mul_le_mul_of_nonneg_left h5 hq
    push_cast
    linarith

/-- The slope of a sequence with small increase is bounded when the slope decreases slowly. -/
theorem slope_le {a b s : ℕ → ℝ} {h : ℕ} {e B : ℝ}
    (ha : ∀ i < h, a (i + 1) = a i + s i * b i) (hs : ∀ i < h, 1 / 2 ≤ s i)
    (hb : ∀ i < h, b i - e ≤ b (i + 1)) (he : 0 ≤ e) (hB : a h - a 0 ≤ B) (hB0 : 0 ≤ B) :
    b 0 * h ≤ 2 * B + e * h ^ 2 := by
  by_contra hcon
  rw [not_le] at hcon
  have hh : 0 < (h : ℝ) := by
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · simp at hcon; linarith
    · exact_mod_cast h0
  have hslope : 0 < b 0 - e * h := by
    by_contra h1
    nlinarith
  have key : ∀ i ≤ h, b 0 - e * i ≤ b i ∧ a 0 + i * (b 0 - e * h) / 2 ≤ a i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hih : (i : ℝ) ≤ h := by exact_mod_cast (by omega : i ≤ h)
      have h3 : b 0 - e * h ≤ b i := by nlinarith
      refine ⟨?_, ?_⟩
      · have := hb i (by omega)
        push_cast
        linarith
      · rw [ha i (by omega)]
        have h4 := mul_le_mul_of_nonneg_right (hs i (by omega)) (hslope.le.trans h3)
        push_cast
        linarith
  have := (key h le_rfl).2
  nlinarith

/-- A sequence whose slope is almost nonnegative at first and decreases slowly stays near its first
value. -/
theorem slow_descent {a b s : ℕ → ℝ} {h : ℕ} {e : ℝ}
    (ha : ∀ i < h, a (i + 1) = a i + s i * b i) (hs : ∀ i < h, 0 ≤ s i) (hs1 : ∀ i < h, s i ≤ 1)
    (hb : ∀ i < h, b i - e ≤ b (i + 1)) (he : 0 ≤ e) (b0 : -e ≤ b 0) {i : ℕ} (hi : i ≤ h) :
    a 0 - e * i ^ 2 ≤ a i ∧ -(e * (i + 1)) ≤ b i := by
  induction i with
  | zero => simpa using b0
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h3 : -(e * (i + 1)) ≤ s i * b i := by
      rcases le_total 0 (b i) with h | h
      · exact le_trans (neg_nonpos.2 (by positivity)) (mul_nonneg (hs i (by omega)) h)
      · have := mul_le_mul_of_nonpos_right (hs1 i (by omega)) h
        linarith
    refine ⟨?_, ?_⟩
    · rw [ha i (by omega)]
      push_cast
      nlinarith [mul_nonneg he (i.cast_nonneg (α := ℝ))]
    · have := hb i (by omega)
      push_cast
      linarith

end FurtherProofs.FigureEight
