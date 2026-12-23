/-
The first two derivatives of the deformed series of the state integrals.
-/
import Canon.Lemmas.KnotResurgence.StateIntegralDescendant
import Mathlib.Analysis.Complex.Liouville

/-!
# The first two derivatives of the deformed series

With `Eₗ⁽ⁿ⁾` the sums `∑_{i>n} qⁱ / (1 - qⁱ)ˡ`, `l = 1, 2`, and `P n = m + A n - B E₁⁽ⁿ⁾`, the
derivatives of order `1` and `2` of the deformed series at `ε = 0` insert `P n` and
`(P n)² - B E₂⁽ⁿ⁾` into the summands.

## Main results

* `StateIntegralDescendant.derivative_one`, `StateIntegralDescendant.derivative_two`: the
  derivatives as series in `n`.
-/

noncomputable section

open Complex Filter Metric

open scoped Topology

namespace StateIntegralDescendant

/-- The sum `∑_{i>n} qⁱ / (1 - qⁱ)`. -/
def lambertOne (q : ℂ) (n : ℕ) : ℂ := ∑' i : ℕ, q ^ (n + 1 + i) / (1 - q ^ (n + 1 + i))

/-- The sum `∑_{i>n} qⁱ / (1 - qⁱ)²`. -/
def lambertTwo (q : ℂ) (n : ℕ) : ℂ := ∑' i : ℕ, q ^ (n + 1 + i) / (1 - q ^ (n + 1 + i)) ^ 2

/-- The logarithmic derivative of the products. -/
def tailLogDeriv (q : ℂ) (n : ℕ) (ε : ℂ) : ℂ :=
  ∑' i : ℕ, -(q ^ (n + 1 + i) * exp ε / (1 - q ^ (n + 1 + i) * exp ε))

variable {q : ℂ} {A B : ℕ}

/-- A radius within which no factor of the products vanishes. -/
theorem exists_radius (hq : q ≠ 0) (hq' : ‖q‖ < 1) :
    ∃ r c : ℝ, 0 < r ∧ r ≤ 1 ∧ c < 1 ∧ ∀ (n i : ℕ), ∀ ε ∈ ball (0 : ℂ) r,
      ‖q ^ (n + 1 + i) * exp ε‖ ≤ ‖q‖ ^ i * c ∧ ‖q ^ (n + 1 + i) * exp ε‖ ≤ c := by
  have hpos := norm_pos_iff.mpr hq
  have hlog : 0 < -Real.log ‖q‖ := neg_pos.mpr (Real.log_neg hpos hq')
  refine ⟨min 1 (-Real.log ‖q‖ / 2), ‖q‖ * Real.exp (-Real.log ‖q‖ / 2),
    lt_min one_pos (by linarith), min_le_left _ _, ?_, fun n i ε hε => ?_⟩
  · calc ‖q‖ * Real.exp (-Real.log ‖q‖ / 2) < ‖q‖ * Real.exp (-Real.log ‖q‖) :=
          mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hpos
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hpos, mul_inv_cancel₀ hpos.ne']
  have he : ‖exp ε‖ ≤ Real.exp (-Real.log ‖q‖ / 2) := by
    rw [norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm ε).trans
      ((mem_ball_zero_iff.mp hε).le.trans (min_le_right _ _)))
  have h1 : ‖q ^ (n + 1 + i) * exp ε‖ ≤ ‖q‖ ^ i * (‖q‖ * Real.exp (-Real.log ‖q‖ / 2)) := by
    rw [norm_mul, norm_pow, ← mul_assoc, ← pow_succ]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg q) hq'.le (by omega)) he (norm_nonneg _)
      (by positivity)
  exact ⟨h1, h1.trans
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg q) hq'.le))⟩

/-- The first derivative of the products, on a neighbourhood of `0`. -/
theorem eventually_hasDerivAt_tail (hq : q ≠ 0) (hq' : ‖q‖ < 1) (n : ℕ) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), HasDerivAt (tail q n) (tail q n ε * tailLogDeriv q n ε) ε := by
  obtain ⟨r, c, hr, hr1, hc, hle⟩ := exists_radius hq hq'
  filter_upwards [ball_mem_nhds (0 : ℂ) hr] with ε hε
  have hε1 : ε ∈ ball (0 : ℂ) 1 := ball_subset_ball hr1 hε
  have hf : ∀ i : ℕ, 1 - q ^ (n + 1 + i) * exp ε ≠ 0 := fun i h => by
    have h2 := (hle n i ε hε).2
    rw [← sub_eq_zero.mp h, norm_one] at h2
    linarith
  set P := fun ε : ℂ => ∏' j : ℕ, (1 - q ^ (n + 1 + j) * exp ε) with hP
  set K := ∏' j : ℕ, (1 - q ^ (j + 1))
  have hsum : Summable fun i : ℕ => ‖q ^ (n + 1 + i) * exp ε‖ :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq').mul_right c).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun i => (hle n i ε hε).1
  have hPne : P ε ≠ 0 := by
    simp only [hP, sub_eq_add_neg]
    refine tprod_one_add_ne_zero_of_summable (fun j => ?_) (by simpa only [norm_neg] using hsum)
    simpa [← sub_eq_add_neg] using hf j
  have hl : ∀ i : ℕ, logDeriv (fun ε : ℂ => 1 - q ^ (n + 1 + i) * exp ε) ε =
      -(q ^ (n + 1 + i) * exp ε / (1 - q ^ (n + 1 + i) * exp ε)) := fun i => by
    simp [logDeriv_apply, neg_div]
  have hls : Summable fun i : ℕ =>
      -(q ^ (n + 1 + i) * exp ε / (1 - q ^ (n + 1 + i) * exp ε)) := by
    refine Summable.of_norm_bounded ((hsum.mul_right (1 - c)⁻¹)) fun i => ?_
    rw [norm_neg, norm_div, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left (inv_anti₀ (sub_pos.mpr hc) ?_) (norm_nonneg _)
    have := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1 + i) * exp ε)
    rw [norm_one] at this
    linarith [(hle n i ε hε).2]
  have hm : MultipliableLocallyUniformlyOn
      (fun (j : ℕ) (ε : ℂ) => 1 - q ^ (n + 1 + j) * exp ε) (ball 0 r) := by
    simp only [sub_eq_add_neg]
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add isOpen_ball
      ((summable_geometric_of_lt_one (norm_nonneg q) hq').mul_right c)
      (Eventually.of_forall fun j δ hδ => ?_) fun _ => by fun_prop
    simpa only [norm_neg] using (hle n j δ hδ).1
  have hlog : logDeriv P ε = tailLogDeriv q n ε := by
    change logDeriv (fun ε => ∏' j, _) ε = _
    rw [logDeriv_tprod_eq_tsum isOpen_ball hε hf (fun i => by fun_prop)
      (by simpa only [hl] using hls) hm hPne, tsum_congr hl, tailLogDeriv]
  have hd : DifferentiableAt ℂ (tail q n) ε :=
    (differentiableOn_tail hq' n).differentiableAt (isOpen_ball.mem_nhds hε1)
  refine hd.hasDerivAt.congr_deriv ?_
  have ht : tail q n = fun ε => P ε * K⁻¹ := funext fun _ => div_eq_mul_inv _ _
  rw [ht, ← hlog, logDeriv_apply, deriv_mul_const_field]
  field_simp

/-- At `0` the logarithmic derivative is `-E₁⁽ⁿ⁾`. -/
theorem tailLogDeriv_zero (n : ℕ) : tailLogDeriv q n 0 = -lambertOne q n := by
  simp [tailLogDeriv, lambertOne, tsum_neg]

/-- The derivative of the logarithmic derivative at `0` is `-E₂⁽ⁿ⁾`. -/
theorem hasDerivAt_tailLogDeriv (hq : q ≠ 0) (hq' : ‖q‖ < 1) (n : ℕ) :
    HasDerivAt (tailLogDeriv q n) (-lambertTwo q n) 0 := by
  obtain ⟨r, c, hr, -, hc, hle⟩ := exists_radius hq hq'
  set F := fun (i : ℕ) (ε : ℂ) => -(q ^ (n + 1 + i) * exp ε / (1 - q ^ (n + 1 + i) * exp ε))
  have hne : ∀ i, ∀ ε ∈ ball (0 : ℂ) r, 1 - q ^ (n + 1 + i) * exp ε ≠ 0 := fun i ε hε h => by
    have h2 := (hle n i ε hε).2
    rw [← sub_eq_zero.mp h, norm_one] at h2
    linarith
  have hF : ∀ i, DifferentiableOn ℂ (F i) (ball 0 r) := fun i =>
    (DifferentiableOn.div (by fun_prop) (by fun_prop) (hne i)).neg
  have hu : Summable fun i : ℕ => ‖q‖ ^ i * c * (1 - c)⁻¹ :=
    ((summable_geometric_of_lt_one (norm_nonneg q) hq').mul_right c).mul_right _
  have hb : ∀ (i : ℕ) (ε : ℂ), ε ∈ ball (0 : ℂ) r → ‖F i ε‖ ≤ ‖q‖ ^ i * c * (1 - c)⁻¹ := by
    intro i ε hε
    rw [norm_neg, norm_div, div_eq_mul_inv]
    refine mul_le_mul (hle n i ε hε).1 (inv_anti₀ (sub_pos.mpr hc) ?_) (by positivity)
      ((norm_nonneg _).trans (hle n i ε hε).1)
    have := norm_sub_norm_le (1 : ℂ) (q ^ (n + 1 + i) * exp ε)
    rw [norm_one] at this
    linarith [(hle n i ε hε).2]
  have h := hasSum_deriv_of_summable_norm hu hF isOpen_ball hb (mem_ball_self hr)
  have hd : ∀ i, deriv (F i) 0 = -(q ^ (n + 1 + i) / (1 - q ^ (n + 1 + i)) ^ 2) := fun i => by
    have h0 := hne i 0 (mem_ball_self hr)
    have h1 := (hasDerivAt_exp (0 : ℂ)).const_mul (q ^ (n + 1 + i))
    refine (h1.div (h1.const_sub 1) h0).neg.deriv.trans ?_
    rw [exp_zero] at h0 ⊢
    ring
  refine ((differentiableOn_tsum_of_summable_norm hu hF isOpen_ball hb).differentiableAt
    (ball_mem_nhds 0 hr)).hasDerivAt.congr_deriv ?_
  rw [← h.tsum_eq, tsum_congr hd, tsum_neg, lambertTwo]

/-- The first two derivatives of a summand at `0`. -/
theorem iteratedDeriv_term (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) (n : ℕ) :
    iteratedDeriv 1 (term A B q m n) 0 =
        term A B q m n 0 * ((m : ℂ) + A * n - B * lambertOne q n) ∧
      iteratedDeriv 2 (term A B q m n) 0 =
        term A B q m n 0 * (((m : ℂ) + A * n - B * lambertOne q n) ^ 2 - B * lambertTwo q n) := by
  set ℓ := fun ε : ℂ => ((m : ℂ) + A * n) + B * tailLogDeriv q n ε with hℓ
  have he : ∀ᶠ ε in 𝓝 (0 : ℂ), HasDerivAt (term A B q m n) (term A B q m n ε * ℓ ε) ε := by
    filter_upwards [eventually_hasDerivAt_tail hq hq' n] with ε hε
    have h := ((((hasDerivAt_id ε).mul_const ((m : ℂ) + A * n)).cexp).const_mul
      ((-1) ^ (A * n) * q ^ (((A * (n * (n + 1) / 2) : ℕ) : ℤ) + m * n))).mul (hε.pow B)
    refine h.congr_deriv ?_
    rcases B with - | B
    · simp [term, hℓ]; ring
    · simp only [term, hℓ, id_eq, Pi.pow_apply, Nat.add_sub_cancel]
      ring
  have hd : deriv (term A B q m n) =ᶠ[𝓝 0] fun ε => term A B q m n ε * ℓ ε :=
    he.mono fun ε hε => hε.deriv
  have h1 : HasDerivAt (term A B q m n) (term A B q m n 0 * ℓ 0) 0 := he.self_of_nhds
  have h2 : HasDerivAt ℓ (B * -lambertTwo q n) 0 :=
    ((hasDerivAt_tailLogDeriv hq hq' n).const_mul _).const_add _
  have hℓ0 : ℓ 0 = (m : ℂ) + A * n - B * lambertOne q n := by
    simp only [hℓ, tailLogDeriv_zero]
    ring
  refine ⟨by rw [iteratedDeriv_one, h1.deriv, hℓ0], ?_⟩
  rw [iteratedDeriv_succ', iteratedDeriv_one, hd.deriv_eq]
  refine (h1.mul h2).deriv.trans ?_
  rw [hℓ0]
  ring

/-- The derivatives of the series are the series of the derivatives. -/
theorem hasSum_iteratedDeriv_term (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) (j : ℕ) :
    HasSum (fun n => iteratedDeriv j (term A B q m n) 0) (derivative A B q j m) := by
  obtain ⟨u, hu, hle⟩ := exists_bound_term (B := B) hA hq hq' m
  have hsum : Summable fun n => iteratedDeriv j (term A B q m n) 0 := by
    refine Summable.of_norm_bounded (hu.mul_left ((j.factorial : ℝ) / (1 / 2 : ℝ) ^ j)) fun n => ?_
    refine (norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (R := 1 / 2) (C := u n) j
      (by norm_num) ?_
      fun ε hε => hle n ε ?_).trans_eq (by ring)
    · refine ((differentiableOn_term hq' m n).mono ?_).diffContOnCl_ball subset_rfl
      exact closedBall_subset_ball (by norm_num)
    · rw [mem_sphere_zero_iff_norm] at hε
      rw [mem_ball_zero_iff, hε]
      norm_num
  refine hsum.hasSum_iff.mpr (tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat ?_)
  have h := ((tendstoUniformlyOn_tsum_nat hu hle).tendstoLocallyUniformlyOn)
  refine ((tendstoLocallyUniformlyOn_iteratedDeriv (fun N =>
    DifferentiableOn.fun_sum fun n _ => differentiableOn_term hq' m n) h j).tendsto_at
      (mem_ball_self one_pos)).congr fun N => ?_
  exact iteratedDeriv_fun_sum fun n _ =>
    ((differentiableOn_term hq' m n).analyticOnNhd isOpen_ball 0
      (mem_ball_self one_pos)).contDiffAt

/-- The derivative of order `0` is the series of the summands at `0`. -/
theorem derivative_zero (m : ℤ) : derivative A B q 0 m = ∑' n, term A B q m n 0 := by
  simp [derivative, series]

/-- The first derivative inserts `m + A n - B E₁⁽ⁿ⁾`. -/
theorem derivative_one (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    derivative A B q 1 m =
      ∑' n, term A B q m n 0 * ((m : ℂ) + A * n - B * lambertOne q n) := by
  rw [← (hasSum_iteratedDeriv_term hA hq hq' m 1).tsum_eq]
  exact tsum_congr fun n => (iteratedDeriv_term hq hq' m n).1

/-- The second derivative inserts the square less `B E₂⁽ⁿ⁾`. -/
theorem derivative_two (hA : 0 < A) (hq : q ≠ 0) (hq' : ‖q‖ < 1) (m : ℤ) :
    derivative A B q 2 m =
      ∑' n, term A B q m n 0 *
        (((m : ℂ) + A * n - B * lambertOne q n) ^ 2 - B * lambertTwo q n) := by
  rw [← (hasSum_iteratedDeriv_term hA hq hq' m 2).tsum_eq]
  exact tsum_congr fun n => (iteratedDeriv_term hq hq' m n).2

end StateIntegralDescendant

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
