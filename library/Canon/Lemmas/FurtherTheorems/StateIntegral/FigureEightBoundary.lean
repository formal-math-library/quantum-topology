/-
The series of the figure-eight knot do not extend beyond the unit circle.
-/
import Canon.Lemmas.KnotResurgence.FigureEightDescendantOne
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# The series of the figure-eight knot do not extend beyond the unit circle

For real `q` between `0` and `1` the series `G⁰` satisfies an identity between its values at all
`m ≥ 1` and the derivatives in `q` at `m = 0` and `m = 1`.  In the limit `q → 1` it excludes
holomorphic continuation.

## Main results

* `FigureEightDescendant.le_wronskian`: the inequality that follows from the identity.
* `FigureEightDescendant.not_summable_laurent`: the Laurent series do not all converge at a number
  outside of the unit disc.
-/

noncomputable section

open Complex Filter Metric Set Topology

namespace FigureEightDescendant

/-- Comparison of the terms with those at a real number. -/
theorem norm_term_le {r : ℝ} (hr : r < 1) {z : ℂ} (h : ‖z‖ ≤ r) (K n : ℕ) :
    ‖term z K n‖ ≤ r ^ (K * n) * ‖term r 0 n‖ := by
  have hr0 : 0 ≤ r := (norm_nonneg z).trans h
  have key (i : ℕ) : ‖1 - (r : ℂ) ^ (i + 1)‖ ≤ ‖1 - z ^ (i + 1)‖ := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg
      (sub_nonneg.2 (pow_le_one₀ hr0 hr.le))]
    have h1 := norm_sub_norm_le (1 : ℂ) (z ^ (i + 1))
    rw [norm_one, norm_pow] at h1
    have h2 := pow_le_pow_left₀ (norm_nonneg z) h (i + 1)
    push_cast
    linarith
  have e (z : ℂ) (K : ℕ) : ‖term z K n‖ = ‖z‖ ^ (n * (n + 1) / 2 + K * n) /
      (∏ i ∈ Finset.range n, ‖1 - z ^ (i + 1)‖) ^ 2 := by
    rw [term, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
      norm_prod, ← Nat.cast_mul, ← Nat.cast_add, zpow_natCast, norm_pow]
  have e0 := e r 0
  rw [Nat.cast_zero, zero_mul, add_zero] at e0
  rw [e, e0, norm_real, Real.norm_of_nonneg hr0, mul_div_assoc', ← pow_add, add_comm (K * n)]
  have hp : 0 < ∏ i ∈ Finset.range n, ‖1 - (r : ℂ) ^ (i + 1)‖ := Finset.prod_pos fun i _ =>
    norm_pos_iff.2 (one_sub_pow_ne_zero (by rwa [norm_real, Real.norm_of_nonneg hr0]) i)
  gcongr with i
  exact key i

/-- The comparison series. -/
theorem summable_comparison {r : ℝ} (hr0 : 0 < r) (hr : r < 1) : Summable fun n => ‖term r 0 n‖ :=
  summable_term (ofReal_ne_zero.2 hr0.ne') (by rwa [norm_real, Real.norm_of_nonneg hr0.le]) 0

/-- For natural `m` the series is holomorphic in the unit disc. -/
theorem differentiableOn_gZero (K : ℕ) : DifferentiableOn ℂ (fun z => gZero z K) (ball 0 1) := by
  intro z hz
  rw [mem_ball_zero_iff] at hz
  obtain ⟨r, hzr, hr⟩ := exists_between hz
  have hr0 := (norm_nonneg z).trans_lt hzr
  refine ((differentiableOn_tsum_of_summable_norm (summable_comparison hr0 hr) (fun n => ?_)
    isOpen_ball fun n w hw => ?_).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzr))).differentiableWithinAt
  · have e : (fun w => term w K n) = fun w : ℂ => (-1) ^ n * w ^ (n * (n + 1) / 2 + K * n) /
        (∏ i ∈ Finset.range n, (1 - w ^ (i + 1))) ^ 2 := funext fun w => by
      rw [term, ← Nat.cast_mul, ← Nat.cast_add, zpow_natCast]
    rw [e]
    refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
    exact pow_ne_zero 2 (Finset.prod_ne_zero_iff.2 fun i _ =>
      one_sub_pow_ne_zero ((mem_ball_zero_iff.1 hw).trans hr) i)
  · refine (norm_term_le hr (mem_ball_zero_iff.1 hw).le K n).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr0.le hr.le)

/-- As `m → ∞` the series tends to `1`. -/
theorem norm_gZero_sub_one_le {r : ℝ} (hr : r < 1) {z : ℂ} (hz : ‖z‖ < r) (K : ℕ) :
    ‖gZero z K - 1‖ ≤ r ^ K * ∑' n, ‖term r 0 n‖ := by
  have hr0 := (norm_nonneg z).trans_lt hz
  have hs := summable_comparison hr0 hr
  have h1 : Summable fun n => term z K n := .of_norm_bounded hs fun n =>
    (norm_term_le hr hz.le K n).trans
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hr0.le hr.le))
  have h0 : term z K 0 = 1 := by simp [term]
  rw [gZero, h1.tsum_eq_zero_add, h0, add_sub_cancel_left, ← tsum_mul_left]
  refine (tsum_of_norm_bounded ((summable_nat_add_iff 1).2 (hs.mul_left (r ^ K))).hasSum
    fun n => ?_).trans ?_
  · refine (norm_term_le hr hz.le K (n + 1)).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact pow_le_pow_of_le_one hr0.le hr.le (Nat.le_mul_of_pos_right K n.succ_pos)
  · have := (hs.mul_left (r ^ K)).tsum_eq_zero_add
    rw [this]
    exact le_add_of_nonneg_left (by positivity)

theorem tendstoLocallyUniformlyOn_gZero :
    TendstoLocallyUniformlyOn (fun (K : ℕ) z => gZero z K) (fun _ => 1) atTop (ball 0 1) := by
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε z hz => ?_
  obtain ⟨r, hzr, hr⟩ := exists_between (mem_ball_zero_iff.1 hz)
  refine ⟨ball 0 r, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hzr)), ?_⟩
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one ((norm_nonneg z).trans hzr.le) hr).mul_const
    (∑' n, ‖term r 0 n‖)
  rw [zero_mul] at h
  filter_upwards [h.eventually_lt_const hε] with K hK w hw
  rw [dist_comm, dist_eq_norm]
  exact (norm_gZero_sub_one_le hr (mem_ball_zero_iff.1 hw) K).trans_lt hK

/-- The Wronskian in `q` of two consecutive values. -/
def wronskian (K : ℕ) (z : ℂ) : ℂ :=
  gZero z K * deriv (fun z => gZero z (K + 1 : ℕ)) z -
    deriv (fun z => gZero z K) z * gZero z (K + 1 : ℕ)

theorem tendsto_wronskian {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun K => wronskian K z) atTop (𝓝 0) := by
  have hz := mem_ball_zero_iff.2 hz
  have h1 := tendstoLocallyUniformlyOn_gZero.tendsto_at hz
  have h2 := (tendstoLocallyUniformlyOn_gZero.deriv (.of_forall differentiableOn_gZero)
    isOpen_ball).tendsto_at hz
  simp only [Function.comp_apply, deriv_const] at h2
  have := (h1.mul ((tendsto_add_atTop_iff_nat 1).2 h2)).sub
    (h2.mul ((tendsto_add_atTop_iff_nat 1).2 h1))
  rw [mul_zero, zero_mul, sub_zero] at this
  exact this

theorem gZero_add_two (K : ℕ) {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ < 1) : gZero z (K + 2 : ℕ) =
    (2 - z ^ (K + 1)) * gZero z (K + 1 : ℕ) - gZero z K := by
  have := recurrence h0 h1 (K + 1 : ℕ)
  rw [zpow_natCast, show ((K + 1 : ℕ) : ℤ) + 1 = (K + 2 : ℕ) by push_cast; ring,
    show ((K + 1 : ℕ) : ℤ) - 1 = K by push_cast; ring] at this
  linear_combination this

/-- **The identity** between consecutive Wronskians. -/
theorem wronskian_eq (K : ℕ) {z : ℂ} (h0 : z ≠ 0) (h1 : ‖z‖ < 1) :
    wronskian K z = wronskian (K + 1) z + (K + 1) * z ^ K * gZero z (K + 1 : ℕ) ^ 2 := by
  have hd (K : ℕ) : DifferentiableAt ℂ (fun z => gZero z K) z :=
    (differentiableOn_gZero K).differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1))
  have hr : deriv (fun z => gZero z (K + 2 : ℕ)) z =
      -((K + 1) * z ^ K) * gZero z (K + 1 : ℕ) +
        (2 - z ^ (K + 1)) * deriv (fun z => gZero z (K + 1 : ℕ)) z -
          deriv (fun z => gZero z K) z := by
    have he : (fun w => gZero w (K + 2 : ℕ)) =ᶠ[𝓝 z]
        fun w => (2 - w ^ (K + 1)) * gZero w (K + 1 : ℕ) - gZero w K := by
      filter_upwards [isOpen_ne.mem_nhds h0, isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h1)]
        with w hw hw'
      exact gZero_add_two K hw (mem_ball_zero_iff.1 hw')
    have h2 := (hasDerivAt_pow (K + 1) z).const_sub 2
    rw [Nat.add_sub_cancel] at h2
    rw [he.deriv_eq, ((h2.fun_mul (hd (K + 1)).hasDerivAt).fun_sub (hd K).hasDerivAt).deriv]
    push_cast
    rfl
  rw [wronskian, wronskian, show K + 1 + 1 = K + 2 from rfl, hr, gZero_add_two K h0 h1]
  ring

/-- At real numbers the series is real. -/
theorem gZero_im (t : ℝ) (m : ℤ) : (gZero t m).im = 0 := by
  refine conj_eq_iff_im.1 ((conj_tsum _).trans (tsum_congr fun n => ?_))
  simp [term]

/-- **The values at all `m ≥ 1` are bounded by the first Wronskian.** -/
theorem le_wronskian {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (K : ℕ) :
    (K + 1) * t ^ K * (gZero t (K + 1 : ℕ)).re ^ 2 ≤ (wronskian 0 t).re := by
  have ht : ‖(t : ℂ)‖ < 1 := by rwa [norm_real, Real.norm_of_nonneg h0.le]
  have e (K : ℕ) : (wronskian K t).re =
      (wronskian (K + 1) t).re + (K + 1) * t ^ K * (gZero t (K + 1 : ℕ)).re ^ 2 := by
    have h2 : gZero t (K + 1 : ℕ) = (gZero t (K + 1 : ℕ)).re :=
      Complex.ext rfl (by rw [gZero_im, ofReal_im])
    rw [wronskian_eq K (ofReal_ne_zero.2 h0.ne') ht, add_re, h2]
    norm_cast
  have ha : Antitone fun K => (wronskian K t).re := antitone_nat_of_succ_le fun K => by
    rw [e K]
    exact le_add_of_nonneg_right (by positivity)
  have h3 : 0 ≤ (wronskian (K + 1) t).re :=
    ha.le_of_tendsto ((continuous_re.tendsto 0).comp (tendsto_wronskian ht)) (K + 1)
  have h4 := ha K.zero_le
  simp only [e K] at h4
  linarith

/-- If the first Wronskian is bounded, limits at `1` are zero. -/
theorem tendsto_zero {B : ℝ} (hB : ∀ᶠ t : ℝ in 𝓝[<] 1, (wronskian 0 t).re ≤ B) {a b : ℂ}
    (ha : Tendsto (fun t : ℝ => gZero t 0) (𝓝[<] 1) (𝓝 a))
    (hb : Tendsto (fun t : ℝ => gZero t 1) (𝓝[<] 1) (𝓝 b)) : a = 0 ∧ b = 0 := by
  have hI : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have h1 : Tendsto (fun t : ℝ => t) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
  have step {K : ℕ} {a b : ℂ} (ha : Tendsto (fun t : ℝ => gZero t K) (𝓝[<] 1) (𝓝 a))
      (hb : Tendsto (fun t : ℝ => gZero t (K + 1 : ℕ)) (𝓝[<] 1) (𝓝 b)) :
      Tendsto (fun t : ℝ => gZero t (K + 2 : ℕ)) (𝓝[<] 1) (𝓝 (b - a)) := by
    have h2 : Tendsto (fun t : ℝ => 2 - (t : ℂ) ^ (K + 1)) (𝓝[<] 1) (𝓝 1) :=
      ((by fun_prop : Continuous fun t : ℝ => 2 - (t : ℂ) ^ (K + 1)).tendsto' 1 1
        (by norm_num)).mono_left nhdsWithin_le_nhds
    have h3 := (h2.mul hb).sub ha
    rw [one_mul] at h3
    refine h3.congr' ?_
    filter_upwards [hI] with t ht
    exact (gZero_add_two K (ofReal_ne_zero.2 ht.1.ne')
      (by rw [norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2)).symm
  have key (j : ℕ) : Tendsto (fun t : ℝ => gZero t (3 * j : ℕ)) (𝓝[<] 1) (𝓝 ((-1) ^ j * a)) ∧
      Tendsto (fun t : ℝ => gZero t (3 * j + 1 : ℕ)) (𝓝[<] 1) (𝓝 ((-1) ^ j * b)) := by
    induction j with
    | zero => simpa using ⟨ha, hb⟩
    | succ j ih =>
      have h2 := step ih.1 ih.2
      have h3 := step ih.2 h2
      have h4 := step h2 h3
      rw [show (-1) ^ j * b - (-1) ^ j * a - (-1) ^ j * b = (-1) ^ (j + 1) * a by ring] at h3 h4
      rw [show (-1) ^ (j + 1) * a - ((-1) ^ j * b - (-1) ^ j * a) =
        (-1) ^ (j + 1) * b by ring] at h4
      exact ⟨h3, h4⟩
  have bound {K : ℕ} {c : ℂ} (hc : Tendsto (fun t : ℝ => gZero t (K + 1 : ℕ)) (𝓝[<] 1) (𝓝 c)) :
      c.im = 0 ∧ (K + 1) * c.re ^ 2 ≤ B := by
    constructor
    · refine tendsto_nhds_unique ((continuous_im.tendsto c).comp hc) ?_
      simp [Function.comp_def, gZero_im]
    · have h2 := (((h1.pow K).const_mul ((K : ℝ) + 1)).mul
        (((continuous_re.tendsto c).comp hc).pow 2))
      rw [one_pow, mul_one] at h2
      refine le_of_tendsto h2 ?_
      filter_upwards [hI, hB] with t ht hB
      exact (le_wronskian ht.1 ht.2 K).trans hB
  have zero {c : ℂ} (h : ∀ j : ℕ, ∃ K ≥ j, ∃ i : ℕ, ((-1) ^ i * c).im = 0 ∧
      (K + 1) * ((-1) ^ i * c).re ^ 2 ≤ B) : c = 0 := by
    have h2 (j : ℕ) : c.im = 0 ∧ j * c.re ^ 2 ≤ B := by
      obtain ⟨K, hK, i, h3, h4⟩ := h j
      have hK : (j : ℝ) ≤ K := by exact_mod_cast hK
      have h5 := sq_nonneg c.re
      rcases neg_one_pow_eq_or ℂ i with e | e
      · rw [e, one_mul] at h3 h4
        exact ⟨h3, by nlinarith⟩
      · rw [e, neg_one_mul] at h3 h4
        rw [neg_im, neg_eq_zero] at h3
        rw [neg_re, neg_sq] at h4
        exact ⟨h3, by nlinarith⟩
    refine Complex.ext ?_ (h2 0).1
    by_contra! h3
    obtain ⟨j, hj⟩ := exists_nat_gt (B / c.re ^ 2)
    exact ((div_lt_iff₀ (sq_pos_of_ne_zero h3)).1 hj).not_ge (h2 j).2
  exact ⟨zero fun j => ⟨3 * j + 2, by lia, j + 1, bound (key (j + 1)).1⟩,
    zero fun j => ⟨3 * j, by lia, j, bound (key j).2⟩⟩

/-- **The two series have no common holomorphic continuation** to a neighbourhood of `1`. -/
theorem not_analyticAt {F₀ F₁ G₀ G₁ : ℂ → ℂ} (h₀ : AnalyticAt ℂ F₀ 1) (h₁ : AnalyticAt ℂ F₁ 1)
    (k₀ : ContinuousAt G₀ 1) (k₁ : ContinuousAt G₁ 1)
    (h : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → F₀ z = gZero z 0 ∧ F₁ z = gZero z 1 ∧ G₀ z = gOne z 0 ∧
      G₁ z = gOne z 1) : False := by
  have hI : ∀ᶠ t : ℝ in 𝓝[<] 1, t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  have hc : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[<] 1) (𝓝 1) :=
    (continuous_ofReal.tendsto' 1 1 ofReal_one).mono_left nhdsWithin_le_nhds
  have hn {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : (t : ℂ) ≠ 0 ∧ ‖(t : ℂ)‖ < 1 :=
    ⟨ofReal_ne_zero.2 ht.1.ne', by rw [norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2⟩
  have a₀ : Tendsto (fun t : ℝ => gZero t 0) (𝓝[<] 1) (𝓝 (F₀ 1)) :=
    (h₀.continuousAt.tendsto.comp hc).congr' (hI.mono fun t ht => (h t (hn ht).1 (hn ht).2).1)
  have a₁ : Tendsto (fun t : ℝ => gZero t 1) (𝓝[<] 1) (𝓝 (F₁ 1)) :=
    (h₁.continuousAt.tendsto.comp hc).congr' (hI.mono fun t ht => (h t (hn ht).1 (hn ht).2).2.1)
  have hw : Tendsto (fun t : ℝ => wronskian 0 t) (𝓝[<] 1)
      (𝓝 (F₀ 1 * deriv F₁ 1 - deriv F₀ 1 * F₁ 1)) := by
    refine (((h₀.continuousAt.mul h₁.deriv.continuousAt).sub
      (h₀.deriv.continuousAt.mul h₁.continuousAt)).tendsto.comp hc).congr' (hI.mono fun t ht => ?_)
    have he : ∀ᶠ z in 𝓝 (t : ℂ), z ≠ 0 ∧ ‖z‖ < 1 :=
      (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)).mem_nhds (hn ht)
    have e₀ : F₀ =ᶠ[𝓝 (t : ℂ)] fun z => gZero z 0 := he.mono fun z hz => (h z hz.1 hz.2).1
    have e₁ : F₁ =ᶠ[𝓝 (t : ℂ)] fun z => gZero z 1 := he.mono fun z hz => (h z hz.1 hz.2).2.1
    simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, wronskian, zero_add, Nat.cast_zero,
      Nat.cast_one]
    rw [e₀.eq_of_nhds, e₁.eq_of_nhds, e₀.deriv_eq, e₁.deriv_eq]
  obtain ⟨z₀, z₁⟩ := tendsto_zero (((continuous_re.tendsto _).comp hw).eventually_le_const
    (lt_add_one _)) a₀ a₁
  have h2 := (a₀.mul (k₁.tendsto.comp hc)).sub ((k₀.tendsto.comp hc).mul a₁)
  rw [z₀, z₁, zero_mul, mul_zero, sub_zero] at h2
  refine two_ne_zero (α := ℂ) (tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) h2)
  filter_upwards [hI] with t ht
  obtain ⟨-, -, e₀, e₁⟩ := h t (hn ht).1 (hn ht).2
  simp only [Function.comp_apply, e₀, e₁]
  exact (casoratian (hn ht).1 (hn ht).2 0).symm

/-- A Laurent series that converges inside and outside of a circle is holomorphic on it. -/
theorem analyticAt_tsum {c : ℤ → ℂ} {p q z₀ : ℂ} (hp₀ : p ≠ 0) (hp : ‖p‖ < ‖z₀‖) (hq : ‖z₀‖ < ‖q‖)
    (hc : Summable fun n => c n * p ^ n) (hc' : Summable fun n => c n * q ^ n) :
    AnalyticAt ℂ (fun z => ∑' n, c n * z ^ n) z₀ := by
  have hU : IsOpen {z : ℂ | ‖p‖ < ‖z‖ ∧ ‖z‖ < ‖q‖} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine (differentiableOn_tsum_of_summable_norm (hc.norm.add hc'.norm) (fun n => ?_) hU
    fun n z hz => ?_).analyticAt (hU.mem_nhds ⟨hp, hq⟩)
  · refine fun z hz => ((differentiableAt_zpow.2 (Or.inl ?_)).const_mul _).differentiableWithinAt
    exact norm_pos_iff.1 ((norm_nonneg p).trans_lt hz.1)
  · have hz₀ := (norm_nonneg p).trans_lt hz.1
    rw [norm_mul, norm_mul, norm_mul, norm_zpow, norm_zpow, norm_zpow, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hp := norm_pos_iff.2 hp₀
    obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
    · simp only [zpow_natCast]
      exact (pow_le_pow_left₀ hz₀.le hz.2.le m).trans (le_add_of_nonneg_left (by positivity))
    · simp only [zpow_neg, zpow_natCast]
      exact (inv_anti₀ (pow_pos hp m) (pow_le_pow_left₀ hp.le hz.1.le m)).trans
        (le_add_of_nonneg_right (by positivity))

/-- **The Laurent series of `G⁰` and `G¹` at `m = 0` and `m = 1` do not all converge** at a number
outside of the unit disc. -/
theorem not_summable_laurent {c : ℕ → Fin 2 → ℤ → ℂ} {q : ℂ} (hq : 1 < ‖q‖)
    (h : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → ∀ k i, HasSum (fun n => c k i n * z ^ n)
      (![gZero z k, gOne z k] i)) :
    ¬ ∀ k < 2, ∀ i, Summable fun n => c k i n * q ^ n := fun hs => by
  have hp : ‖(2⁻¹ : ℂ)‖ < 1 := by norm_num
  have ha (k : ℕ) (hk : k < 2) (i : Fin 2) := analyticAt_tsum (p := 2⁻¹) (z₀ := 1) (by norm_num)
    (by rwa [norm_one]) (by rwa [norm_one])
    (h _ (by norm_num) hp k i).summable (hs k hk i)
  refine not_analyticAt (ha 0 two_pos 0) (ha 1 one_lt_two 0) (ha 0 two_pos 1).continuousAt
    (ha 1 one_lt_two 1).continuousAt fun z hz hz₁ => ⟨(h z hz hz₁ 0 0).tsum_eq,
      (h z hz hz₁ 1 0).tsum_eq, (h z hz hz₁ 0 1).tsum_eq, (h z hz hz₁ 1 1).tsum_eq⟩

end FigureEightDescendant

end
