import Canon.Lemmas.Analysis.EulerMaclaurin
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# The asymptotic expansion of the logarithm of Barnes' `G (N + 1)`

For a natural number `N`, `log G (N + 1) = ∑ j < N, (N - j) * log j`.  Euler–Maclaurin, applied
to `log x` and to `x * log x`, gives its expansion to all orders in `1 / N`.  The linear term is
found from Stirling's formula; the constant is left existential.

## Main results

* `GopakumarVafa.exists_isBigO_sum_sub_mul_log`: the expansion to all orders.
-/

noncomputable section

open Filter Asymptotics Finset Real EulerMaclaurin
open scoped Nat Topology

namespace GopakumarVafa

/-- An antiderivative of `log`, followed by `log` and its successive derivatives. -/
def logDerivs : ℕ → ℝ → ℝ
  | 0, x => x * log x - x
  | 1, x => log x
  | i + 2, x => (-1) ^ i * i ! / x ^ (i + 1)

/-- An antiderivative of `x * log x`, followed by `x * log x` and its successive derivatives. -/
def mulLogDerivs : ℕ → ℝ → ℝ
  | 0, x => x ^ 2 / 2 * log x - x ^ 2 / 4
  | 1, x => x * log x
  | 2, x => log x + 1
  | i + 3, x => (-1) ^ i * i ! / x ^ (i + 1)

/-- The derivative of a reciprocal power with its alternating factorial. -/
theorem hasDerivAt_div_pow (i : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ (-1) ^ i * i ! / y ^ (i + 1))
      ((-1) ^ (i + 1) * (i + 1) ! / x ^ (i + 2)) x := by
  refine ((hasDerivAt_const x ((-1 : ℝ) ^ i * i !)).div (hasDerivAt_pow (i + 1) x)
    (pow_ne_zero _ hx)).congr_deriv ?_
  rw [Nat.factorial_succ, Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

/-- Each member of `logDerivs` has the next one as its derivative. -/
theorem hasDerivAt_logDerivs (i : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (logDerivs i) (logDerivs (i + 1) x) x := by
  rcases i with _ | _ | i
  · refine (((hasDerivAt_id x).mul (hasDerivAt_log hx)).sub (hasDerivAt_id x)).congr_deriv ?_
    simp [logDerivs, hx]
  · exact (hasDerivAt_log hx).congr_deriv (by simp [logDerivs])
  · exact hasDerivAt_div_pow i hx

/-- Each member of `mulLogDerivs` has the next one as its derivative. -/
theorem hasDerivAt_mulLogDerivs (i : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (mulLogDerivs i) (mulLogDerivs (i + 1) x) x := by
  rcases i with _ | _ | _ | i
  · refine ((((hasDerivAt_pow 2 x).div_const 2).mul (hasDerivAt_log hx)).sub
      ((hasDerivAt_pow 2 x).div_const 4)).congr_deriv ?_
    simp only [mulLogDerivs]
    field_simp
    ring
  · refine ((hasDerivAt_id x).mul (hasDerivAt_log hx)).congr_deriv ?_
    simp [mulLogDerivs, hx]
  · refine ((hasDerivAt_log hx).add_const 1).congr_deriv ?_
    simp [mulLogDerivs]
  · exact hasDerivAt_div_pow i hx

/-- The coefficient `B_{2g} / (2g (2g - 2))` of `N ^ (2 - 2g)`. -/
def barnesCoeff (g : ℕ) : ℝ :=
  (bernoulli (2 * g) : ℝ) / (2 * g * (2 * g - 2))

/-- The expansion of `log G (N + 1)` up to genus `K`, without its constant term. -/
def barnesSeries (K : ℕ) (N : ℕ) : ℝ :=
  (N : ℝ) ^ 2 / 2 * log N - 3 / 4 * (N : ℝ) ^ 2 + (N : ℝ) / 2 * log (2 * π)
    - 1 / 12 * log N + ∑ g ∈ Finset.Icc 2 K, barnesCoeff g / (N : ℝ) ^ (2 * g - 2)

/-- The two Euler–Maclaurin main terms combine into the series of `log G (N + 1)`. -/
theorem mul_mainTerm_sub_mainTerm (K : ℕ) {N : ℕ} (hN : N ≠ 0) :
    (N : ℝ) * mainTerm logDerivs 1 (2 * K + 3) N - mainTerm mulLogDerivs 1 (2 * K + 3) N =
      barnesSeries (K + 1) N - (N : ℝ) / 2 * log (2 * π) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  induction K with
  | zero =>
    simp [mainTerm, Finset.sum_range_succ, barnesSeries, logDerivs, mulLogDerivs,
      bernoulli_two, bernoulli_eq_zero_of_odd (show Odd 3 by decide) (by norm_num)]
    field_simp
    ring
  | succ k ih =>
    have h : ∀ F, mainTerm F 1 (2 * (k + 1) + 3) (N : ℝ) = mainTerm F 1 (2 * k + 3) (N : ℝ) +
        (bernoulli (2 * (k + 2)) : ℝ) / (2 * (k + 2)) ! * F (2 * (k + 2)) (N : ℝ) := fun F ↦ by
      have h5 : bernoulli (2 * k + 5) = 0 :=
        bernoulli_eq_zero_of_odd ⟨k + 2, by ring⟩ (by omega)
      simp [mainTerm, show 2 * (k + 1) + 3 + 1 = (2 * k + 3 + 1) + 1 + 1 by ring,
        show 2 * k + 3 + 1 + 1 = 2 * k + 5 by ring,
        show 2 * (k + 2) = 2 * k + 3 + 1 by ring, Finset.sum_range_succ, h5]
    have hs : barnesSeries (k + 1 + 1) N = barnesSeries (k + 1) N +
        barnesCoeff (k + 2) / (N : ℝ) ^ (2 * k + 2) := by
      rw [barnesSeries, barnesSeries, Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1 + 1),
        show 2 * (k + 1 + 1) - 2 = 2 * k + 2 by omega]
      ring
    have hl : logDerivs (2 * (k + 2)) (N : ℝ) = (2 * k + 2) ! / (N : ℝ) ^ (2 * k + 3) := by
      rw [show 2 * (k + 2) = 2 * k + 2 + 2 by ring, logDerivs, Even.neg_one_pow ⟨k + 1, by ring⟩,
        one_mul]
    have hm : mulLogDerivs (2 * (k + 2)) (N : ℝ) = -(2 * k + 1) ! / (N : ℝ) ^ (2 * k + 2) := by
      rw [show 2 * (k + 2) = 2 * k + 1 + 3 by ring, mulLogDerivs, Odd.neg_one_pow ⟨k, rfl⟩,
        neg_one_mul]
    rw [h, h, hs, hl, hm]
    have hc : barnesCoeff (k + 2) = (bernoulli (2 * (k + 2)) : ℝ) / (2 * (k + 2)) ! *
        ((2 * k + 2) ! + (2 * k + 1) !) := by
      rw [barnesCoeff, show 2 * (k + 2) = 2 * k + 1 + 1 + 1 + 1 by ring, Nat.factorial_succ,
        Nat.factorial_succ, Nat.factorial_succ (2 * k + 1)]
      push_cast
      rw [show 2 * ((k : ℝ) + 2) - 2 = 2 * ((k : ℝ) + 1) by ring]
      field_simp
      ring
    rw [hc, pow_succ (N : ℝ) (2 * k + 2)]
    have hN2 : (N : ℝ) * ((2 * k + 2) ! / ((N : ℝ) ^ (2 * k + 2) * N)) =
        (2 * k + 2) ! / (N : ℝ) ^ (2 * k + 2) := by
      field_simp
    linear_combination ih + (bernoulli (2 * (k + 2)) : ℝ) / (2 * (k + 2)) ! * hN2

/-- The sum of `log j` over `1 ≤ j < N` is `N log N - N - log N / 2 + log (2π) / 2` up to `o(1)`. -/
theorem tendsto_sum_log_sub :
    Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Ico 1 N, log j - ((N : ℝ) * log N - N - log N / 2))
      atTop (𝓝 (log (2 * π) / 2)) := by
  have h := (Stirling.tendsto_stirlingSeq_sqrt_pi.log (sqrt_ne_zero'.2 pi_pos)).add_const
    (log 2 / 2)
  rw [show log √π + log 2 / 2 = log (2 * π) / 2 by
    rw [log_sqrt pi_pos.le, log_mul two_ne_zero pi_ne_zero]; ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs : ∀ n : ℕ, ∑ j ∈ Finset.Ico 1 (n + 1), log j = log (n ! : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Ico_succ_top (Nat.le_add_left 1 n), ih, Nat.factorial_succ]
      push_cast
      rw [log_mul (by positivity) (by positivity)]
      ring
  have hsum := hs N
  rw [Finset.sum_Ico_succ_top hN] at hsum
  rw [Stirling.log_stirlingSeq_formula, log_mul two_ne_zero hN'.ne',
    log_div hN'.ne' (exp_pos 1).ne', log_exp]
  linarith

/-- For each order, the error after Euler–Maclaurin is a constant up to `O (N ^ (-2K))`. -/
theorem exists_abs_sum_sub_mul_log_sub_le (K : ℕ) :
    ∃ C K' : ℝ, ∀ N : ℕ, 1 ≤ N →
      |∑ j ∈ range N, ((N : ℝ) - j) * log j - barnesSeries (K + 1) N - C| ≤
        K' / (N : ℝ) ^ (2 * K) := by
  have hx : ∀ x : ℝ, 1 ≤ x → x ≠ 0 := fun x hx ↦ (zero_lt_one.trans_le hx).ne'
  obtain ⟨C₁, K₁, h₁⟩ := exists_abs_sum_Ico_sub_sub_le (F := logDerivs) (m := 2 * K + 3)
    (p := 2 * K + 1) (K := (2 * K + 2) !) (by omega)
    (fun i _ x h ↦ hasDerivAt_logDerivs i (hx x h))
    (fun x h ↦ by
      have h0 : 0 < x := zero_lt_one.trans_le h
      simp [logDerivs, abs_div, abs_of_pos h0])
  obtain ⟨C₂, K₂, h₂⟩ := exists_abs_sum_Ico_sub_sub_le (F := mulLogDerivs) (m := 2 * K + 3)
    (p := 2 * K) (K := (2 * K + 1) !) (by omega)
    (fun i _ x h ↦ hasDerivAt_mulLogDerivs i (hx x h))
    (fun x h ↦ by
      have h0 : 0 < x := zero_lt_one.trans_le h
      simp [mulLogDerivs, abs_div, abs_of_pos h0])
  simp only [show logDerivs 1 = fun x ↦ log x from rfl] at h₁
  simp only [show mulLogDerivs 1 = fun x ↦ x * log x from rfl] at h₂
  have hC₁ : C₁ = log (2 * π) / 2 := by
    have hb : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Ico 1 N, log j -
        mainTerm logDerivs 1 (2 * K + 3) N) atTop (𝓝 C₁) := by
      refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
        ((eventually_ge_atTop 1).mono h₁) ?_)
      exact tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (by omega)).comp tendsto_natCast_atTop_atTop)
    have hd : Tendsto (fun N : ℕ ↦ mainTerm logDerivs 1 (2 * K + 3) N -
        ((N : ℝ) * log N - N - log N / 2)) atTop (𝓝 0) := by
      have he : ∀ x : ℝ, mainTerm logDerivs 1 (2 * K + 3) x - (x * log x - x - log x / 2) =
          ∑ i ∈ range (2 * K + 2),
            (bernoulli (i + 2) : ℝ) / (i + 2) ! * ((-1) ^ i * i ! / x ^ (i + 1)) := fun x ↦ by
        simp [mainTerm, Finset.sum_range_succ' _ (2 * K + 3), Finset.sum_range_succ' _ (2 * K + 2),
          logDerivs]
        ring
      simp only [he]
      rw [← Finset.sum_const_zero (s := range (2 * K + 2))]
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      rw [← mul_zero ((bernoulli (i + 2) : ℝ) / (i + 2) !)]
      exact (tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop i.succ_ne_zero).comp tendsto_natCast_atTop_atTop)).const_mul _
    have := hb.add hd
    rw [add_zero] at this
    refine tendsto_nhds_unique (this.congr fun N ↦ ?_) tendsto_sum_log_sub
    ring
  refine ⟨-C₂, K₁ + K₂, fun N hN ↦ ?_⟩
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have e : ∑ j ∈ range N, ((N : ℝ) - j) * log j =
      (N : ℝ) * ∑ j ∈ Finset.Ico 1 N, log j - ∑ j ∈ Finset.Ico 1 N, (j : ℝ) * log j := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)]
    simp [sub_mul]
  have key : ∑ j ∈ range N, ((N : ℝ) - j) * log j - barnesSeries (K + 1) N - -C₂ =
      (N : ℝ) * (∑ j ∈ Finset.Ico 1 N, log j - mainTerm logDerivs 1 (2 * K + 3) N - C₁) -
        (∑ j ∈ Finset.Ico 1 N, (j : ℝ) * log j - mainTerm mulLogDerivs 1 (2 * K + 3) N - C₂) := by
    rw [e, hC₁]
    linear_combination mul_mainTerm_sub_mainTerm K (Nat.ne_of_gt hN)
  rw [key]
  refine (abs_sub _ _).trans
    ((add_le_add (?_ : _ ≤ K₁ / (N : ℝ) ^ (2 * K)) (h₂ N hN)).trans_eq (by ring))
  rw [abs_mul, abs_of_pos hN']
  refine (mul_le_mul_of_nonneg_left (h₁ N hN) hN'.le).trans_eq ?_
  rw [pow_succ]
  field_simp

/-- The expansion of `log G (N + 1) = ∑ j < N, (N - j) log j` to all orders: one constant `C`
serves for every order `K`. -/
theorem exists_isBigO_sum_sub_mul_log :
    ∃ C : ℝ, ∀ K : ℕ, (fun N : ℕ ↦ ∑ j ∈ range N, ((N : ℝ) - j) * log j - barnesSeries K N - C)
      =O[atTop] fun N : ℕ ↦ ((N : ℝ) ^ (2 * K))⁻¹ := by
  choose C K' h using exists_abs_sum_sub_mul_log_sub_le
  have hbig : ∀ K, (fun N : ℕ ↦ ∑ j ∈ range N, ((N : ℝ) - j) * log j - barnesSeries (K + 1) N -
      C K) =O[atTop] fun N : ℕ ↦ ((N : ℝ) ^ (2 * K))⁻¹ := fun K ↦ by
    refine .of_bound (K' K) ((eventually_ge_atTop 1).mono fun N hN ↦ ?_)
    rw [norm_inv, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast, ← div_eq_mul_inv]
    exact h K N hN
  have hterm : ∀ K, (fun N : ℕ ↦ barnesSeries (K + 1) N - barnesSeries K N)
      =O[atTop] fun N : ℕ ↦ ((N : ℝ) ^ (2 * K))⁻¹ := fun K ↦ by
    rcases K with _ | K
    · exact (isBigO_zero _ _).congr_left fun N ↦ by simp [barnesSeries]
    · refine ((isBigO_refl (fun N : ℕ ↦ ((N : ℝ) ^ (2 * (K + 1)))⁻¹) atTop).const_mul_left
        (barnesCoeff (K + 2))).congr_left fun N ↦ ?_
      rw [barnesSeries, barnesSeries, Finset.sum_Icc_succ_top (by omega : 2 ≤ K + 1 + 1),
        show 2 * (K + 1 + 1) - 2 = 2 * (K + 1) by omega]
      ring
  have hK : ∀ K, (fun N : ℕ ↦ ∑ j ∈ range N, ((N : ℝ) - j) * log j - barnesSeries K N - C K)
      =O[atTop] fun N : ℕ ↦ ((N : ℝ) ^ (2 * K))⁻¹ := fun K ↦
    ((hbig K).add (hterm K)).congr_left fun N ↦ by ring
  have hlim : ∀ K, 1 ≤ K → Tendsto (fun N : ℕ ↦
      ∑ j ∈ range N, ((N : ℝ) - j) * log j - barnesSeries 0 N) atTop (𝓝 (C K)) := fun K hK1 ↦ by
    have h0 := (hK K).trans_tendsto (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (show 2 * K ≠ 0 by omega)).comp tendsto_natCast_atTop_atTop))
    have h1 : Tendsto (fun N : ℕ ↦ barnesSeries K N - barnesSeries 0 N) atTop (𝓝 0) := by
      simp only [barnesSeries, add_sub_add_left_eq_sub, Finset.Icc_eq_empty_of_lt two_pos,
        Finset.sum_empty, sub_zero]
      rw [← Finset.sum_const_zero (s := Finset.Icc 2 K)]
      refine tendsto_finsetSum _ fun g hg ↦ ?_
      have := (Finset.mem_Icc.1 hg).1
      exact tendsto_const_nhds.div_atTop
        ((tendsto_pow_atTop (show 2 * g - 2 ≠ 0 by omega)).comp tendsto_natCast_atTop_atTop)
    have := (h0.add h1).add_const (C K)
    rw [add_zero, zero_add] at this
    exact this.congr fun N ↦ by ring
  refine ⟨C 1, fun K ↦ ?_⟩
  rcases K with _ | K
  · have := (hlim 1 le_rfl).sub_const (C 1)
    rw [sub_self] at this
    exact this.isBigO_one ℝ |>.congr_right fun N ↦ by simp
  · exact (hK (K + 1)).congr_left fun N ↦ by
      rw [tendsto_nhds_unique (hlim 1 le_rfl) (hlim (K + 1) (by omega))]

end GopakumarVafa
