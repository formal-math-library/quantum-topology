/-
The asymptotics of the regularised step solutions.
-/
import Canon.Lemmas.QuantumGroup.GTL.Tensor.StepSolution

/-!
# Asymptotics of the regularised step solutions

Let `B` be `exp (-a / z ^ 2 + O(z⁻³))` at infinity.  Its regularised step solution `Ψ`, for a step
`ω` and `κ = -a / ω`, has the poles in the cone that is spanned by `-1` and `-ω`, up to translation.
As the distance from this cone and the real part tend to infinity, `Ψ s` is asymptotic to
`s ^ (-κ) = exp (-log s • κ)`.

## Main results

* `FurtherNotions.AbelianQKZ.tendsto_regStepSolution_mul_exp`
-/

noncomputable section

open Filter Topology Finset QuantumGroup.GTL

namespace FurtherNotions.AbelianQKZ

/-- The sum of the inverse cubes of an arithmetic progression of complex numbers that keeps the
distance `d` from the origin. -/
theorem sum_inv_cube_le {ω : ℂ} (hω : ω ≠ 0) {d : ℝ} (hd : ‖ω‖ ≤ d) {z : ℂ}
    (hz : ∀ n : ℕ, d ≤ ‖z + n * ω‖) (N : ℕ) :
    ∑ n ∈ range N, (‖z + n * ω‖ ^ 3)⁻¹ ≤ 256 * ‖ω‖⁻¹ * (d ^ 2)⁻¹ := by
  have hb : 0 < ‖ω‖ := norm_pos_iff.2 hω
  have hd0 : 0 < d := hb.trans_le hd
  rcases N.eq_zero_or_pos with rfl | hN
  · simp only [range_zero, sum_empty]; positivity
  obtain ⟨m, hm, hmin⟩ := exists_min_image (range N) (fun n : ℕ => ‖z + n * ω‖)
    ⟨0, mem_range.2 hN⟩
  -- the terms grow linearly with the distance of the index from `m`
  have key : ∀ n ∈ range N, ∀ k : ℕ, ((n : ℝ) - m = k ∨ (m : ℝ) - n = k) →
      (‖z + n * ω‖ ^ 3)⁻¹ ≤ 64 * (‖ω‖ ^ 3)⁻¹ * ((2 * d / ‖ω‖ + k) ^ 3)⁻¹ := by
    intro n hn k hk
    have h1 : ‖((n : ℂ) - m) * ω‖ = k * ‖ω‖ := by
      rw [norm_mul]
      congr 1
      rcases hk with hk | hk
      · rw [show (n : ℂ) - m = ((k : ℝ) : ℂ) by rw [← hk]; push_cast; ring, Complex.norm_real,
          Real.norm_natCast]
      · rw [show (n : ℂ) - m = -((k : ℝ) : ℂ) by rw [← hk]; push_cast; ring, norm_neg,
          Complex.norm_real, Real.norm_natCast]
    have h2 := norm_sub_le (z + n * ω) (z + m * ω)
    rw [show z + n * ω - (z + m * ω) = ((n : ℂ) - m) * ω by ring, h1] at h2
    have h3 := hmin n hn
    have h4 := hz n
    have h5 : ‖ω‖ / 4 * (2 * d / ‖ω‖ + k) ≤ ‖z + n * ω‖ := by
      have : ‖ω‖ / 4 * (2 * d / ‖ω‖ + k) = d / 2 + k * ‖ω‖ / 4 := by field_simp; ring
      rw [this]
      linarith
    have h6 : 64 * (‖ω‖ ^ 3)⁻¹ * ((2 * d / ‖ω‖ + k) ^ 3)⁻¹ =
        ((‖ω‖ / 4 * (2 * d / ‖ω‖ + k)) ^ 3)⁻¹ := by
      rw [mul_pow, mul_inv, div_pow, inv_div, show (4 : ℝ) ^ 3 = 64 by norm_num]
      ring
    rw [h6]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h5 3)
  have hy : (2 : ℝ) ≤ 2 * d / ‖ω‖ := by rw [le_div_iff₀ hb]; linarith
  have hcub := fun M => sum_range_inv_cube_le hy M
  have hsplit : ∑ n ∈ range N, (‖z + n * ω‖ ^ 3)⁻¹ =
      ∑ n ∈ range m, (‖z + (m - 1 - n : ℕ) * ω‖ ^ 3)⁻¹ +
        ∑ n ∈ range (N - m), (‖z + (m + n : ℕ) * ω‖ ^ 3)⁻¹ := by
    rw [← sum_range_add_sum_Ico _ (mem_range.1 hm).le, sum_Ico_eq_sum_range,
      sum_range_reflect (fun n : ℕ => (‖z + n * ω‖ ^ 3)⁻¹)]
  have hm' := mem_range.1 hm
  have hfac : 64 * (‖ω‖ ^ 3)⁻¹ * (4 * ((2 * d / ‖ω‖) ^ 2)⁻¹) = 64 * ‖ω‖⁻¹ * (d ^ 2)⁻¹ := by
    field_simp
    norm_num
  have h1 : ∑ n ∈ range m, (‖z + (m - 1 - n : ℕ) * ω‖ ^ 3)⁻¹ ≤ 64 * ‖ω‖⁻¹ * (d ^ 2)⁻¹ := by
    rw [← hfac]
    refine (sum_le_sum fun n hn => ?_).trans ((le_of_eq (mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (hcub m) (by positivity)))
    have hn' := mem_range.1 hn
    refine (key (m - 1 - n) (mem_range.2 (by omega)) (n + 1) (Or.inr ?_)).trans ?_
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    · refine mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
        (pow_le_pow_left₀ (by positivity) ?_ 3)) (by positivity)
      push_cast
      linarith
  have h2 : ∑ n ∈ range (N - m), (‖z + (m + n : ℕ) * ω‖ ^ 3)⁻¹ ≤ 64 * ‖ω‖⁻¹ * (d ^ 2)⁻¹ := by
    rw [← hfac]
    refine (sum_le_sum fun n hn => ?_).trans ((le_of_eq (mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (hcub (N - m)) (by positivity)))
    have hn' := mem_range.1 hn
    exact key (m + n) (mem_range.2 (by omega)) n (Or.inl (by push_cast; ring))
  rw [hsplit]
  refine (add_le_add h1 h2).trans ?_
  have : 0 ≤ ‖ω‖⁻¹ * (d ^ 2)⁻¹ := by positivity
  nlinarith

/-- In the right half plane the logarithm of `z + 1` is that of `z` and that of `1 + z⁻¹`. -/
theorem log_add_one_eq {z : ℂ} (hz : 0 < z.re) :
    Complex.log (z + 1) = Complex.log z + Complex.log (1 + z⁻¹) := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h1 : 0 < (1 + z⁻¹).re := by
    have : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
    rw [Complex.add_re, Complex.one_re, Complex.inv_re]
    positivity
  have h10 : 1 + z⁻¹ ≠ 0 := fun h => by simp [h] at h1
  rw [← (Complex.log_mul_eq_add_log_iff hz0 h10).2 ?_, mul_add, mul_one, mul_inv_cancel₀ hz0]
  have a1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  have a2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl h1))
  exact ⟨by linarith, by linarith⟩

/-- The difference of two logarithms and the inverse. -/
theorem norm_inv_sub_log_sub_log_le {z : ℂ} (hz : 2 ≤ z.re) :
    ‖(z + 1)⁻¹ - (Complex.log (z + 1) - Complex.log z)‖ ≤ 2 * (z.re ^ 2)⁻¹ := by
  have h2 : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h3 : z.re ≤ ‖z + 1‖ := (by simp : z.re ≤ (z + 1).re).trans (Complex.re_le_norm _)
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by linarith)
  have hz1 : z + 1 ≠ 0 := norm_pos_iff.1 (by linarith)
  have hi : ‖z⁻¹‖ ≤ 1 / 2 := by
    rw [norm_inv, one_div]
    exact inv_anti₀ two_pos (hz.trans h2)
  rw [log_add_one_eq (by linarith), add_sub_cancel_left,
    show (z + 1)⁻¹ - Complex.log (1 + z⁻¹) =
      -(Complex.log (1 + z⁻¹) - z⁻¹) - (z * (z + 1))⁻¹ by field_simp; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, two_mul]
  refine add_le_add ((Complex.norm_log_one_add_sub_self_le (hi.trans_lt (by norm_num))).trans ?_) ?_
  · have h4 : (1 - ‖z⁻¹‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) two_pos]
      linarith
    have h5 : ‖z⁻¹‖ ^ 2 ≤ (z.re ^ 2)⁻¹ := by
      rw [norm_inv, inv_pow]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) h2 2)
    have h6 : 0 ≤ ‖z⁻¹‖ ^ 2 := by positivity
    nlinarith
  · rw [norm_inv, norm_mul, sq]
    exact inv_anti₀ (by positivity) (mul_le_mul h2 h3 (by linarith) (by positivity))

/-- The sums of the regularised inverses are `-log s` up to `O(1 / Re s)`. -/
theorem eventually_norm_sum_add_log_le {s : ℂ} (hs : 2 ≤ s.re) :
    ∀ᶠ N : ℕ in atTop, ‖(Real.eulerMascheroniConstant : ℂ) +
      ∑ m ∈ range N, ((s + ((m : ℂ) + 1))⁻¹ - ((m : ℂ) + 1)⁻¹) + Complex.log s‖ ≤ 9 / s.re := by
  have hs0 : 0 < s.re := by linarith
  set T : ℕ → ℂ := fun N => ∑ m ∈ range N,
    ((s + m + 1)⁻¹ - (Complex.log (s + m + 1) - Complex.log (s + m)))
  have hT : ∀ N, ‖T N‖ ≤ 8 / s.re := fun N => by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun (m : ℕ) _ =>
      norm_inv_sub_log_sub_log_le (z := s + m) ?_).trans ?_)
    · simpa using hs.trans (le_add_of_nonneg_right m.cast_nonneg)
    rw [← mul_sum]
    have := sum_range_inv_sq_le (c := s.re - 1) (x := fun m => (s + m).re ^ 2) (by linarith) N
      fun n _ => by
        have : (s + n).re = s.re - 1 + n + 1 := by simp; ring
        rw [this]
        nlinarith [sq_nonneg (s.re - 1 + n + 1)]
    refine (mul_le_mul_of_nonneg_left this two_pos.le).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) hs0]
    linarith
  have e : ∀ N : ℕ, (Real.eulerMascheroniConstant : ℂ) +
      ∑ m ∈ range N, ((s + ((m : ℂ) + 1))⁻¹ - ((m : ℂ) + 1)⁻¹) + Complex.log s =
      T N + ((Real.eulerMascheroniConstant : ℂ) - ((harmonic N : ℝ) - Real.log N : ℝ) +
        (Complex.log (s + N) - (Real.log N : ℝ))) := fun N => by
    have h1 : ∑ m ∈ range N, (Complex.log (s + m + 1) - Complex.log (s + m)) =
        Complex.log (s + N) - Complex.log s := by
      have := sum_range_sub (fun m : ℕ => Complex.log (s + m)) N
      simpa [add_assoc] using this
    have h2 : ((harmonic N : ℝ) : ℂ) = ∑ m ∈ range N, ((m : ℂ) + 1)⁻¹ := by
      simp [harmonic]
    have h3 : T N = ∑ m ∈ range N, (s + m + 1)⁻¹ - (Complex.log (s + N) - Complex.log s) := by
      rw [← h1, ← sum_sub_distrib]
    rw [h3, Complex.ofReal_sub, h2, sum_sub_distrib]
    simp only [← add_assoc]
    ring
  have h1 : Tendsto (fun N : ℕ => (Real.eulerMascheroniConstant : ℂ) -
      ((harmonic N : ℝ) - Real.log N : ℝ)) atTop (𝓝 0) := by
    have := (Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log
    simpa [Function.comp_def] using this.const_sub (Real.eulerMascheroniConstant : ℂ)
  have h2 : Tendsto (fun N : ℕ => Complex.log (s + N) - (Real.log N : ℝ)) atTop (𝓝 0) := by
    have h3 : Tendsto (fun N : ℕ => Complex.log (1 + s / N)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun N : ℕ => 1 + s / N) atTop (𝓝 1) := by
        simpa using (tendsto_const_div_atTop_nhds_zero_nat s).const_add 1
      simpa using h4.clog (by simp)
    refine h3.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have h5 : s + N = ((N : ℝ) : ℂ) * (1 + s / N) := by
      push_cast
      field_simp
      ring
    have h6 : 1 + s / N ≠ 0 := fun h => by
      have := congrArg Complex.re h5
      rw [h] at this
      simp at this
      linarith
    rw [h5, Complex.log_ofReal_mul hN' h6]
    simp
  have h3 := (h1.add h2).norm
  rw [add_zero, norm_zero] at h3
  filter_upwards [h3.eventually (eventually_lt_nhds (show 0 < 1 / s.re by positivity))] with N hN
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (hT N) hN.le).trans_eq ?_)
  ring

variable {R : Type*} [NormedCommRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
  {B L : ℂ → R} {a : R} {F : Finset ℂ} {ω : ℂ}

/-- The logarithm of the step solution at a point whose translates by multiples of the step keep
the distance `d` from the origin. -/
theorem exists_log_bound (h : IsStep B L a F) (hω : ω ≠ 0) :
    ∃ D K : ℝ, 0 < D ∧ 0 ≤ K ∧ ∀ (w : ℂ) (d : ℝ), D ≤ d → (∀ n : ℕ, d ≤ ‖w + n * ω‖) →
      (∀ n : ℕ, w + n * ω ∉ F) ∧ ∀ N : ℕ,
        ∏ n ∈ range N, B (w + n * ω) = NormedSpace.exp (-∑ n ∈ range N, L (w + n * ω)) ∧
          ‖∑ n ∈ range N, L (w + n * ω) - (ω⁻¹ * (w⁻¹ - (w + N * ω)⁻¹)) • a‖ ≤
            K * (d ^ 2)⁻¹ := by
  obtain ⟨r₀, C, hr₀⟩ := h.atInfty
  have hb : 0 < ‖ω‖ := norm_pos_iff.2 hω
  refine ⟨max ‖ω‖ (r₀ + 1), (|C| + 2 * (‖ω‖ * ‖a‖)) * (256 * ‖ω‖⁻¹), hb.trans_le (le_max_left _ _),
    by positivity, fun w d hd hw => ?_⟩
  simp only [max_le_iff] at hd
  have hd0 : 0 < d := hb.trans_le hd.1
  have hz : ∀ n : ℕ, r₀ < ‖w + n * ω‖ := fun n => by linarith [hw n]
  refine ⟨fun n => (hr₀ _ (hz n)).1, fun N => ⟨?_, ?_⟩⟩
  · rw [← sum_neg_distrib, cexp_sum]
    exact prod_congr rfl fun n _ => (hr₀ _ (hz n)).2.2.1
  set z : ℕ → ℂ := fun n => w + n * ω
  have hpos : ∀ n : ℕ, 0 < ‖z n‖ := fun n => hd0.trans_le (hw n)
  have hne : ∀ n, z n ≠ 0 := fun n => norm_pos_iff.1 (hpos n)
  have hterm : ∀ n, ‖L (z n) - (ω⁻¹ * ((z n)⁻¹ - (z (n + 1))⁻¹)) • a‖ ≤
      (|C| + ‖ω‖ * ‖a‖) * (‖z n‖ ^ 3)⁻¹ + ‖ω‖ * ‖a‖ * (‖z (n + 1)‖ ^ 3)⁻¹ := by
    intro n
    have hsucc : z (n + 1) = z n + ω := by simp only [z]; push_cast; ring
    have e : ω⁻¹ * ((z n)⁻¹ - (z (n + 1))⁻¹) = ((z n) ^ 2)⁻¹ - ω / ((z n) ^ 2 * z (n + 1)) := by
      have h1 := hne (n + 1)
      rw [hsucc] at h1 ⊢
      field_simp [hne n]
      ring
    rw [e, sub_smul, ← sub_add]
    refine (norm_add_le _ _).trans ?_
    rw [add_mul, add_assoc, ← mul_add]
    refine add_le_add ((hr₀ _ (hz n)).2.2.2.trans
      (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) ?_
    rw [norm_smul, norm_div, norm_mul, norm_pow, div_mul_eq_mul_div, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 := hpos n
    have h2 := hpos (n + 1)
    rcases le_total ‖z n‖ ‖z (n + 1)‖ with h | h
    · refine (inv_anti₀ (by positivity) ?_).trans (le_add_of_nonneg_right (by positivity))
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    · refine (inv_anti₀ (by positivity) ?_).trans (le_add_of_nonneg_left (by positivity))
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2.le h 2) h2.le
  have htel : (ω⁻¹ * (w⁻¹ - (w + N * ω)⁻¹)) • a =
      ∑ n ∈ range N, (ω⁻¹ * ((z n)⁻¹ - (z (n + 1))⁻¹)) • a := by
    rw [← sum_smul, ← mul_sum, sum_range_sub']
    simp [z]
  rw [htel, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun n _ => hterm n).trans ?_)
  have h1 := sum_inv_cube_le hω hd.1 hw N
  have h2 := sum_inv_cube_le hω hd.1 (z := w + ω) (fun n => by
    rw [show w + ω + n * ω = w + (n + 1 : ℕ) * ω by push_cast; ring]
    exact hw (n + 1)) N
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  have h3 : ∑ n ∈ range N, (‖z (n + 1)‖ ^ 3)⁻¹ = ∑ n ∈ range N, (‖w + ω + n * ω‖ ^ 3)⁻¹ :=
    sum_congr rfl fun n _ => by simp only [z]; push_cast; ring_nf
  rw [h3]
  have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |C| + ‖ω‖ * ‖a‖)
  have h5 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ ‖ω‖ * ‖a‖)
  refine (add_le_add h4 h5).trans_eq ?_
  ring

/-- **The step solution away from its poles** is `exp (κ / w)`, `κ = -a / ω`, up to `O(d⁻²)`. -/
theorem exists_stepSolution_bound (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) :
    ∃ D K : ℝ, 0 < D ∧ 0 ≤ K ∧ ∀ (w : ℂ) (d : ℝ), D ≤ d → (∀ n : ℕ, d ≤ ‖w + n * ω‖) →
      w ∈ stepSet F ω ∧
        ‖stepSolution B ω w * NormedSpace.exp (-(w⁻¹ • -(ω⁻¹ • a))) - 1‖ ≤ K * (d ^ 2)⁻¹ := by
  have hω0 : ω ≠ 0 := fun h0 => hω 0 le_rfl (by simp [h0])
  have hb : 0 < ‖ω‖ := norm_pos_iff.2 hω0
  obtain ⟨D, K, hD, hK, hlog⟩ := exists_log_bound h hω0
  obtain ⟨C', δ, hδ, hC', he⟩ := exists_norm_exp_sub_one_le (R := R)
  refine ⟨max (max D 1) (K / δ + 1), C' * K, by positivity, by positivity, fun w d hd hw => ?_⟩
  simp only [max_le_iff] at hd
  obtain ⟨⟨hd1, hd2⟩, hd3⟩ := hd
  obtain ⟨hF, hlog⟩ := hlog w d hd1 hw
  have hmem : w ∈ stepSet F ω := hF
  refine ⟨hmem, ?_⟩
  set e : ℕ → R := fun N => -(∑ n ∈ range N, L (w + n * ω)) + -(w⁻¹ • -(ω⁻¹ • a))
  set β : ℕ → ℝ := fun N => K * (d ^ 2)⁻¹ + ‖ω‖⁻¹ * ‖a‖ * ‖w + N * ω‖⁻¹
  have heb : ∀ N, ‖e N‖ ≤ β N := by
    intro N
    have he' : e N = -(∑ n ∈ range N, L (w + n * ω) - (ω⁻¹ * (w⁻¹ - (w + N * ω)⁻¹)) • a) +
        (ω⁻¹ * (w + N * ω)⁻¹) • a := by
      simp only [e, smul_neg, neg_neg, smul_smul]
      module
    rw [he']
    refine (norm_add_le _ _).trans (add_le_add ((norm_neg _).trans_le (hlog N).2) (le_of_eq ?_))
    rw [norm_smul, norm_mul, norm_inv, norm_inv]
    ring
  have hβ : Tendsto β atTop (𝓝 (K * (d ^ 2)⁻¹)) := by
    have h0 : Tendsto (fun N : ℕ => ‖w + N * ω‖⁻¹) atTop (𝓝 0) := by
      refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (f := fun N : ℕ => ‖ω‖ * N - ‖w‖)
        (fun N => ?_) (tendsto_atTop_add_const_right _ _
          (tendsto_natCast_atTop_atTop.const_mul_atTop hb)))
      have := norm_sub_le (w + N * ω) w
      rw [add_sub_cancel_left, norm_mul, Complex.norm_natCast] at this
      linarith [mul_comm (N : ℝ) ‖ω‖]
    simpa using (h0.const_mul (‖ω‖⁻¹ * ‖a‖)).const_add (K * (d ^ 2)⁻¹)
  have hlt : K * (d ^ 2)⁻¹ < δ := by
    have hd0 : 0 < d := hD.trans_le hd1
    rw [← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
    have : K < δ * d := by
      have := (div_lt_iff₀ hδ).1 (show K / δ < d by linarith)
      linarith [mul_comm d δ]
    nlinarith [mul_le_mul_of_nonneg_left (le_self_pow₀ hd2 two_ne_zero) hδ.le]
  have hlim := ((h.tendsto_stepSolution hω hmem).mul_const
    (NormedSpace.exp (-(w⁻¹ • -(ω⁻¹ • a))))).sub_const 1
  have hfin := le_of_tendsto_of_tendsto hlim.norm (hβ.const_mul C')
    ((hβ.eventually (eventually_lt_nhds hlt)).mono fun N hN => ?_)
  · exact hfin.trans_eq (mul_assoc _ _ _).symm
  · show ‖(∏ n ∈ range N, B (w + n * ω)) * _ - 1‖ ≤ _
    rw [(hlog N).1, ← cexp_add]
    exact (he _ ((heb N).trans hN.le)).trans (mul_le_mul_of_nonneg_left (heb N) hC')

/-- **The asymptotics of the regularised step solution:** it is near `exp (-log s • κ)` when the
real part of `s` and the distance of the poles are large. -/
theorem exists_regStepSolution_bound (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t) {c : ℝ}
    (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ (s : ℂ) (d : ℝ), D ≤ d → d ≤ s.re →
      (∀ n m : ℕ, c * (d + m) ≤ ‖s + ((m : ℂ) + 1) + n * ω‖) → s ∈ regStepSet F ω ∧
        ‖regStepSolution B ω (-(ω⁻¹ • a)) s * NormedSpace.exp (Complex.log s • -(ω⁻¹ • a)) - 1‖ ≤
          ε := by
  obtain ⟨D, K, hD, hK, hstep⟩ := exists_stepSolution_bound h hω
  obtain ⟨C', δ, hδ, hC', he⟩ := exists_norm_exp_sub_one_le (R := R)
  set κ := -(ω⁻¹ • a)
  -- the two bounds as functions of the distance
  set x : ℝ → ℝ := fun d => Real.exp (K * (c ^ 2)⁻¹ * (2 / (d - 1))) - 1
  set y : ℝ → ℝ := fun d => C' * (9 / d * ‖κ‖)
  have hx : Tendsto x atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℝ => 2 / (d - 1)) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_right _ (-1) tendsto_id).const_div_atTop 2
    have := (Real.continuous_exp.tendsto _).comp (h1.const_mul (K * (c ^ 2)⁻¹))
    simpa [x, Function.comp_def] using this.sub_const 1
  have hy : Tendsto (fun d : ℝ => 9 / d * ‖κ‖) atTop (𝓝 0) := by
    simpa using (tendsto_id.const_div_atTop (9 : ℝ)).mul_const ‖κ‖
  have hy' : Tendsto y atTop (𝓝 0) := by simpa using hy.const_mul C'
  have hxy : Tendsto (fun d => x d * y d + x d + y d) atTop (𝓝 0) := by
    simpa using ((hx.mul hy').add hx).add hy'
  obtain ⟨D₁, hD₁⟩ := eventually_atTop.1
    ((hxy.eventually (eventually_le_nhds hε)).and (hy.eventually (eventually_le_nhds hδ)))
  refine ⟨max (max D₁ 2) (D / c), fun s d hd hds hs => ?_⟩
  simp only [max_le_iff, div_le_iff₀ hc] at hd
  obtain ⟨⟨hd1, hd2⟩, hd3⟩ := hd
  have hw : ∀ m : ℕ, s + ((m : ℂ) + 1) ∈ stepSet F ω ∧
      ‖stepSolution B ω (s + ((m : ℂ) + 1)) *
        NormedSpace.exp (-((s + ((m : ℂ) + 1))⁻¹ • κ)) - 1‖ ≤ K * ((c * (d + m)) ^ 2)⁻¹ :=
    fun m => hstep _ (c * (d + m)) (by nlinarith [m.cast_nonneg (α := ℝ)]) fun n => hs n m
  have hmem : s ∈ regStepSet F ω := fun n m => (hw m).1 n
  refine ⟨hmem, ?_⟩
  have hlim := (((h.regStepSolution_spec hω hmem).1.mul_const
    (NormedSpace.exp (Complex.log s • κ))).sub_const 1).norm
  refine le_of_tendsto hlim ?_
  filter_upwards [eventually_norm_sum_add_log_le (hd2.trans hds)] with N hN
  set g : ℂ := (Real.eulerMascheroniConstant : ℂ) +
    ∑ m ∈ range N, ((s + ((m : ℂ) + 1))⁻¹ - ((m : ℂ) + 1)⁻¹) + Complex.log s with hg
  have e : NormedSpace.exp ((Real.eulerMascheroniConstant : ℂ) • κ) *
      (∏ m ∈ range N, (stepSolution B ω (s + ((m : ℂ) + 1)) *
        NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • κ)))) * NormedSpace.exp (Complex.log s • κ) =
      (∏ m ∈ range N, (stepSolution B ω (s + ((m : ℂ) + 1)) *
        NormedSpace.exp (-((s + ((m : ℂ) + 1))⁻¹ • κ)))) * NormedSpace.exp (g • κ) := by
    have h1 : NormedSpace.exp (g • κ) = NormedSpace.exp ((Real.eulerMascheroniConstant : ℂ) • κ) *
        (∏ m ∈ range N, (NormedSpace.exp ((s + ((m : ℂ) + 1))⁻¹ • κ) *
          NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • κ)))) * NormedSpace.exp (Complex.log s • κ) := by
      simp only [← cexp_add, ← cexp_sum]
      congr 1
      rw [hg, add_smul, add_smul, sum_smul]
      congr 2
      exact sum_congr rfl fun m _ => by rw [sub_smul, sub_eq_add_neg]
    have h2 : ∀ m : ℕ, NormedSpace.exp (-((s + ((m : ℂ) + 1))⁻¹ • κ)) *
        NormedSpace.exp ((s + ((m : ℂ) + 1))⁻¹ • κ) = 1 := fun m => by
      rw [← cexp_add, neg_add_cancel, NormedSpace.exp_zero]
    have h3 : (∏ m ∈ range N, NormedSpace.exp (-((s + ((m : ℂ) + 1))⁻¹ • κ))) *
        ∏ m ∈ range N, NormedSpace.exp ((s + ((m : ℂ) + 1))⁻¹ • κ) = 1 := by
      rw [← prod_mul_distrib]
      exact prod_eq_one fun m _ => h2 m
    rw [h1]
    simp only [prod_mul_distrib]
    linear_combination -(NormedSpace.exp ((Real.eulerMascheroniConstant : ℂ) • κ) *
      (∏ m ∈ range N, stepSolution B ω (s + ((m : ℂ) + 1))) *
      (∏ m ∈ range N, NormedSpace.exp (-(((m : ℂ) + 1)⁻¹ • κ))) *
      NormedSpace.exp (Complex.log s • κ)) * h3
  rw [e]
  have hd0 : 0 < d := by linarith
  have hX : ‖(∏ m ∈ range N, (stepSolution B ω (s + ((m : ℂ) + 1)) *
      NormedSpace.exp (-((s + ((m : ℂ) + 1))⁻¹ • κ)))) - 1‖ ≤ x d := by
    refine (norm_prod_sub_one_le _ _).trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
    refine (sum_le_sum fun m _ => (hw m).2).trans ?_
    simp only [mul_pow, mul_inv, ← mul_assoc]
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (sum_range_inv_sq_le (c := d - 1) (by linarith) N
      fun n _ => ?_) (by positivity)
    rw [show d - 1 + n + 1 = d + n by ring]
    nlinarith [sq_nonneg (d + n)]
  have hgκ : ‖g • κ‖ ≤ 9 / d * ‖κ‖ := by
    rw [norm_smul]
    refine mul_le_mul_of_nonneg_right (hN.trans ?_) (norm_nonneg _)
    exact div_le_div_of_nonneg_left (by norm_num) hd0 hds
  have hY : ‖NormedSpace.exp (g • κ) - 1‖ ≤ y d :=
    (he _ (hgκ.trans (hD₁ d hd1).2)).trans (mul_le_mul_of_nonneg_left hgκ hC')
  refine (norm_mul_sub_one_le _ _).trans (le_trans ?_ (hD₁ d hd1).1)
  have := norm_nonneg (NormedSpace.exp (g • κ) - 1)
  gcongr
  exact (norm_nonneg _).trans hX

/-- **The regularised step solution in an asymptotic zone** is regular and asymptotic to
`exp (-log s • κ)`: the real part of `s` tends to infinity and, if the real part of the step is
negative, so does the real part of `s / n` for a direction `n` perpendicular to the step. -/
theorem tendsto_regStepSolution_mul_exp (h : IsStep B L a F) (hω : ∀ t : ℝ, t ≤ 0 → ω ≠ t)
    {α : Type*} {l : Filter α} {s : α → ℂ} (hs : Tendsto (fun x => (s x).re) l atTop)
    (hz : 0 ≤ ω.re ∨ ∃ n : ℂ, (ω / n).re = 0 ∧ 0 < (n⁻¹).re ∧
      Tendsto (fun x => (s x / n).re) l atTop) :
    (∀ᶠ x in l, s x ∈ regStepSet F ω) ∧
      Tendsto (fun x => regStepSolution B ω (-(ω⁻¹ • a)) (s x) *
        NormedSpace.exp (Complex.log (s x) • -(ω⁻¹ • a))) l (𝓝 1) := by
  -- the distance from the poles
  obtain ⟨c, hc, hcone⟩ : ∃ c > 0, ∀ d : ℝ, 0 ≤ d → ∀ᶠ x in l, d ≤ (s x).re ∧
      ∀ n m : ℕ, c * (d + m) ≤ ‖s x + ((m : ℂ) + 1) + n * ω‖ := by
    rcases hz with hz | ⟨v, hv0, hv1, hv⟩
    · refine ⟨1, one_pos, fun d _ => (hs.eventually_ge_atTop d).mono fun x hx =>
        ⟨hx, fun n m => ?_⟩⟩
      refine le_trans ?_ (Complex.re_le_norm _)
      have : 0 ≤ (n : ℝ) * ω.re := by positivity
      simp
      linarith
    · have hv0' : v ≠ 0 := fun e => by simp [e] at hv1
      have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0'
      refine ⟨‖v‖ * (v⁻¹).re, mul_pos hvn hv1, fun d hd =>
        ((hs.eventually_ge_atTop d).and (hv.eventually_ge_atTop (d * (v⁻¹).re))).mono
          fun x hx => ⟨hx.1, fun n m => ?_⟩⟩
      have h1 : ((s x + ((m : ℂ) + 1) + n * ω) / v).re =
          (s x / v).re + ((m : ℝ) + 1) * (v⁻¹).re := by
        have : (s x + ((m : ℂ) + 1) + n * ω) / v =
            s x / v + ((m + 1 : ℝ) : ℂ) * v⁻¹ + ((n : ℝ) : ℂ) * (ω / v) := by
          push_cast
          field_simp
        rw [this, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          hv0, mul_zero, add_zero]
      have h2 := Complex.re_le_norm ((s x + ((m : ℂ) + 1) + n * ω) / v)
      rw [norm_div, le_div_iff₀ hvn, h1] at h2
      refine le_trans ?_ h2
      nlinarith [hx.2, mul_pos hvn hv1]
  refine ⟨?_, ?_⟩
  · obtain ⟨D, hD⟩ := exists_regStepSolution_bound h hω hc one_pos
    exact (hcone (max D 0) (le_max_right _ _)).mono fun x hx =>
      (hD _ _ (le_max_left _ _) hx.1 hx.2).1
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨D, hD⟩ := exists_regStepSolution_bound h hω hc (half_pos hε)
    refine (hcone (max D 0) (le_max_right _ _)).mono fun x hx => ?_
    rw [dist_eq_norm]
    exact (hD _ _ (le_max_left _ _) hx.1 hx.2).2.trans_lt (half_lt_self hε)

end FurtherNotions.AbelianQKZ

end
