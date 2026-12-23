/-
Cut-off functions on the strip with bounded variation.
-/
import Canon.Lemmas.FloerAnalysis.CPT.LogCutoff

/-!
# Cut-off functions on the strip

Cut-off functions whose squared gradient has a bounded integral and whose variations along the edges
are bounded: long ones in the direction of time, steps, and those that vanish near a point, with one
bound for all radii.

## Main definitions

* `SeidelSmith.IsCutoff M χ`: cut-off functions of variation at most `M`.

## Main results

* `SeidelSmith.IsCutoff.mul`: products of cut-off functions.
* `SeidelSmith.isCutoff_of_box`: functions whose derivative is small against the size of a square
  that contains its support.
* `SeidelSmith.exists_isCutoff_height`, `SeidelSmith.exists_isCutoff_step`,
  `SeidelSmith.exists_isCutoff_point`: the cut-off functions.
-/

open Set Filter MeasureTheory Metric FloerAnalysis FloerAnalysis.Cutoff
open scoped ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

/-- The *cut-off functions* of variation at most `M` on the strip: their values lie between zero and
one, and `M` bounds the integral of the squared gradient and the variations along the edges. -/
structure IsCutoff (M : ℝ≥0∞) (χ : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 χ
  mem_Icc : ∀ z, χ z ∈ Icc (0 : ℝ) 1
  lintegral_le : ∫⁻ z in Icc (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal (gradSq χ z) ≤ M
  edge_le : ∀ σ ∈ ({0, 1} : Set ℝ), ∫⁻ t, ENNReal.ofReal |fderiv ℝ χ (σ, t) (0, 1)| ≤ M

/-- Products of cut-off functions are cut-off functions. -/
theorem IsCutoff.mul {M N : ℝ≥0∞} {χ η : ℝ × ℝ → ℝ} (h : IsCutoff M χ) (h' : IsCutoff N η) :
    IsCutoff (2 * M + 2 * N) (χ * η) where
  contDiff := h.contDiff.mul h'.contDiff
  mem_Icc z := ⟨mul_nonneg (h.mem_Icc z).1 (h'.mem_Icc z).1,
    mul_le_one₀ (h.mem_Icc z).2 (h'.mem_Icc z).1 (h'.mem_Icc z).2⟩
  lintegral_le := by
    have hm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
        Measurable fun z => ENNReal.ofReal (gradSq f z) :=
      (continuous_gradSq hf).measurable.ennreal_ofReal
    calc ∫⁻ z in Icc (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal (gradSq (χ * η) z)
        ≤ ∫⁻ z in Icc (0 : ℝ) 1 ×ˢ univ,
            (2 * ENNReal.ofReal (gradSq χ z) + 2 * ENNReal.ofReal (gradSq η z)) :=
          lintegral_mono fun z => by
            have h1 := gradSq_mul_le (h.contDiff.differentiable one_ne_zero)
              (h'.contDiff.differentiable one_ne_zero) h.mem_Icc h'.mem_Icc (p := z)
            refine (ENNReal.ofReal_le_ofReal h1).trans (le_of_eq ?_)
            rw [ENNReal.ofReal_add (by linarith [gradSq_nonneg χ z])
              (by linarith [gradSq_nonneg η z]),
              ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
      _ = 2 * (∫⁻ z in Icc (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal (gradSq χ z)) +
            2 * ∫⁻ z in Icc (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal (gradSq η z) := by
          rw [lintegral_add_left ((hm h.contDiff).const_mul _),
            lintegral_const_mul _ (hm h.contDiff),
            lintegral_const_mul _ (hm h'.contDiff)]
      _ ≤ 2 * M + 2 * N := by gcongr <;> [exact h.lintegral_le; exact h'.lintegral_le]
  edge_le σ hσ := by
    have hm {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ 1 f) :
        Measurable fun t : ℝ => ENNReal.ofReal |fderiv ℝ f (σ, t) (0, 1)| :=
      (((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply
        continuous_const).abs.measurable.ennreal_ofReal
    calc ∫⁻ t, ENNReal.ofReal |fderiv ℝ (χ * η) (σ, t) (0, 1)|
        ≤ ∫⁻ t, (ENNReal.ofReal |fderiv ℝ χ (σ, t) (0, 1)| +
            ENNReal.ofReal |fderiv ℝ η (σ, t) (0, 1)|) := lintegral_mono fun t => by
          rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 := h.contDiff.differentiable one_ne_zero (σ, t)
          have h2 := h'.contDiff.differentiable one_ne_zero (σ, t)
          rw [fderiv_mul h1 h2]
          simp only [add_apply, smul_apply, smul_eq_mul]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (h.mem_Icc _).1, abs_of_nonneg (h'.mem_Icc _).1,
            add_comm]
          exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (h'.mem_Icc _).2)
            (mul_le_of_le_one_left (abs_nonneg _) (h.mem_Icc _).2)
      _ = _ := lintegral_add_left (hm h.contDiff) _
      _ ≤ M + N := add_le_add (h.edge_le σ hσ) (h'.edge_le σ hσ)
      _ ≤ 2 * M + 2 * N := by
          rw [two_mul, two_mul]
          exact add_le_add le_self_add le_self_add

/-- **Functions with small derivatives**, against the size of a square that contains the support. -/
theorem isCutoff_of_box {χ : ℝ × ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (h1 : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    {b : ℝ × ℝ} {R N : ℝ} (hR : 0 < R) (hN : 0 ≤ N)
    (hd : ∀ z, |fderiv ℝ χ z (1, 0)| ≤ N / R ∧ |fderiv ℝ χ z (0, 1)| ≤ N / R)
    (h0 : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∉ closedBall b R → fderiv ℝ χ z = 0) :
    IsCutoff (ENNReal.ofReal (8 * N ^ 2 + 2 * N)) χ where
  contDiff := hχ
  mem_Icc := h1
  lintegral_le := by
    have hms : MeasurableSet (closedBall b R) := measurableSet_closedBall
    have hle (z : ℝ × ℝ) (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) : ENNReal.ofReal (gradSq χ z) ≤
        (closedBall b R).indicator (fun _ => ENNReal.ofReal (2 * (N / R) ^ 2)) z := by
      by_cases hzb : z ∈ closedBall b R
      · rw [indicator_of_mem hzb, gradSq]
        refine ENNReal.ofReal_le_ofReal ?_
        have h2 := sq_le_sq' (neg_le_of_abs_le (hd z).1) (le_of_abs_le (hd z).1)
        have h3 := sq_le_sq' (neg_le_of_abs_le (hd z).2) (le_of_abs_le (hd z).2)
        linarith
      · rw [gradSq, h0 z hz hzb]
        simp
    have hvol : volume (closedBall b R) = ENNReal.ofReal ((2 * R) ^ 2) := by
      rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
        Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity), sq]
    calc ∫⁻ z in Icc (0 : ℝ) 1 ×ˢ univ, ENNReal.ofReal (gradSq χ z)
        ≤ ∫⁻ z in Icc (0 : ℝ) 1 ×ˢ univ,
            (closedBall b R).indicator (fun _ => ENNReal.ofReal (2 * (N / R) ^ 2)) z :=
          setLIntegral_mono' (measurableSet_Icc.prod MeasurableSet.univ) hle
      _ ≤ ∫⁻ z, (closedBall b R).indicator (fun _ => ENNReal.ofReal (2 * (N / R) ^ 2)) z :=
          setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (8 * N ^ 2) := by
          rw [lintegral_indicator_const hms, hvol, ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
          ring
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  edge_le σ hσ := by
    have hmem (t : ℝ) : ((σ, t) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := by
      rcases hσ with rfl | rfl <;> simp
    have hle (t : ℝ) : ENNReal.ofReal |fderiv ℝ χ (σ, t) (0, 1)| ≤
        (closedBall b.2 R).indicator (fun _ => ENNReal.ofReal (N / R)) t := by
      by_cases ht : t ∈ closedBall b.2 R
      · rw [indicator_of_mem ht]
        exact ENNReal.ofReal_le_ofReal (hd _).2
      · rw [h0 _ (hmem t) fun h => ht (mem_closedBall.2
          ((le_max_right _ _).trans (mem_closedBall.1 h)))]
        simp
    calc ∫⁻ t, ENNReal.ofReal |fderiv ℝ χ (σ, t) (0, 1)|
        ≤ ∫⁻ t, (closedBall b.2 R).indicator (fun _ => ENNReal.ofReal (N / R)) t :=
          lintegral_mono hle
      _ = ENNReal.ofReal (2 * N) := by
          rw [lintegral_indicator_const measurableSet_closedBall, Real.volume_closedBall,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          field_simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg N])

/-- One minus a cut-off function is a cut-off function. -/
theorem IsCutoff.one_sub {M : ℝ≥0∞} {χ : ℝ × ℝ → ℝ} (h : IsCutoff M χ) :
    IsCutoff M fun z => 1 - χ z := by
  have hd (z : ℝ × ℝ) : fderiv ℝ (fun z => 1 - χ z) z = -fderiv ℝ χ z := by rw [fderiv_const_sub]
  refine ⟨contDiff_const.sub h.contDiff, fun z => ⟨by linarith [(h.mem_Icc z).2],
    by linarith [(h.mem_Icc z).1]⟩, ?_, fun σ hσ => ?_⟩
  · simpa [gradSq, hd] using h.lintegral_le
  · simpa [hd] using h.edge_le σ hσ

theorem hasFDerivAt_comp_snd {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => f z.2) (deriv f z.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
  ((hf.differentiable one_ne_zero) z.2).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_snd

theorem hasFDerivAt_comp_fst {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (z : ℝ × ℝ) :
    HasFDerivAt (fun z : ℝ × ℝ => f z.1) (deriv f z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
  ((hf.differentiable one_ne_zero) z.1).hasDerivAt.comp_hasFDerivAt z hasFDerivAt_fst

/-- **Plateaus** at all scales: functions that are one up to `a` and vanish from `b` on. -/
theorem exists_plateau {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ N : ℝ, 0 ≤ N ∧ ∀ L : ℝ, 0 < L →
    ∃ f : ℝ → ℝ, ContDiff ℝ 1 f ∧ (∀ t, f t ∈ Icc (0 : ℝ) 1) ∧ (∀ t, |t| ≤ a * L → f t = 1) ∧
      (∀ t, b * L ≤ |t| → f t = 0 ∧ deriv f t = 0) ∧ ∀ t, |deriv f t| ≤ N / (b * L) := by
  obtain ⟨M, hM⟩ := exists_abs_deriv_profile_le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hd : 0 < b ^ 2 - a ^ 2 := by nlinarith
  refine ⟨6 * M * b ^ 2 / (b ^ 2 - a ^ 2), by positivity, fun L hL => ⟨fun t =>
    profile (1 + 3 * ((t / L) ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)), contDiff_profile.comp (by fun_prop),
    fun t => profile_mem _, fun t ht => profile_eq_one ?_, ?_⟩⟩
  · have h1 : (t / L) ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs, abs_div, abs_of_pos hL]
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hL).2 ht) 2
    have : 3 * ((t / L) ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
    linarith
  have hder (t : ℝ) : HasDerivAt
      (fun t => profile (1 + 3 * ((t / L) ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)))
      (deriv profile (1 + 3 * ((t / L) ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2)) *
        (6 * t / L ^ 2 / (b ^ 2 - a ^ 2))) t := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + 3 * ((t / L) ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))
        (6 * t / L ^ 2 / (b ^ 2 - a ^ 2)) t := by
      refine ((((((hasDerivAt_id t).div_const L).fun_pow 2).sub_const (a ^ 2)).const_mul
        3).div_const (b ^ 2 - a ^ 2)).const_add 1 |>.congr_deriv ?_
      simp only [id, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
      have hL' := hL.ne'
      field_simp
      ring
    exact ((contDiff_profile.differentiable one_ne_zero) _).hasDerivAt.comp t h1
  have hfar (t : ℝ) (ht : b * L ≤ |t|) :
      4 ≤ 1 + 3 * ((t / L) ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) := by
    have h1 : b ^ 2 ≤ (t / L) ^ 2 := by
      rw [← sq_abs (t / L), abs_div, abs_of_pos hL]
      exact pow_le_pow_left₀ (by linarith) ((le_div_iff₀ hL).2 ht) 2
    have h2 : 3 ≤ 3 * ((t / L) ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2) := by
      rw [le_div_iff₀ hd]
      linarith
    linarith
  refine ⟨fun t ht => ⟨profile_eq_zero (hfar t ht), ?_⟩, fun t => ?_⟩
  · rw [(hder t).deriv, deriv_profile_eq_zero (.inr (hfar t ht)), zero_mul]
  rw [(hder t).deriv]
  rcases le_total (b * L) |t| with ht | ht
  · rw [deriv_profile_eq_zero (.inr (hfar t ht)), zero_mul, abs_zero]
    have : 0 < b := by linarith
    positivity
  · have hb : 0 < b := by linarith
    rw [abs_mul, abs_div, abs_div, abs_mul, abs_of_pos hd,
      abs_of_pos (by positivity : (0 : ℝ) < L ^ 2), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc |deriv profile (1 + 3 * ((t / L) ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))| *
          (6 * |t| / L ^ 2 / (b ^ 2 - a ^ 2)) ≤ M * (6 * (b * L) / L ^ 2 / (b ^ 2 - a ^ 2)) := by
          gcongr
          exact hM _
      _ = 6 * M * b ^ 2 / (b ^ 2 - a ^ 2) / (b * L) := by field_simp

/-- **Long cut-off functions** in the direction of time. -/
theorem exists_isCutoff_height : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ L : ℝ, 1 / 2 ≤ L → ∃ χ : ℝ × ℝ → ℝ,
    IsCutoff M χ ∧ (∀ z, |z.2| ≤ L → χ z = 1) ∧ ∀ z, 2 * L ≤ |z.2| → χ z = 0 := by
  obtain ⟨N, hN, h⟩ := exists_plateau one_pos one_lt_two
  refine ⟨ENNReal.ofReal (8 * N ^ 2 + 2 * N), ENNReal.ofReal_ne_top, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  obtain ⟨f, hf, hf1, hf₁, hf₀, hd⟩ := h L hL0
  have hder := fun z => (hasFDerivAt_comp_snd hf z).fderiv
  refine ⟨fun z => f z.2, isCutoff_of_box (χ := fun z => f z.2) (b := 0) (R := 2 * L)
    (hf.comp contDiff_snd) (fun z => hf1 _) (by positivity) hN (fun z => ?_) fun z hz hzb => ?_,
    fun z hz => hf₁ _ (by simpa using hz), fun z hz => (hf₀ _ hz).1⟩
  · rw [hder]
    simpa using ⟨by positivity, hd z.2⟩
  · have : 2 * L ≤ |z.2| := by
      by_contra! h0
      refine hzb (mem_closedBall_zero_iff.2 (max_le ?_ h0.le))
      rw [Real.norm_eq_abs, abs_of_nonneg hz.1.1]
      linarith [hz.1.2]
    rw [hder, (hf₀ _ this).2, zero_smul]

/-- **Steps** in the direction of time, up for `s = 1` and down for `s = -1`. -/
theorem exists_isCutoff_step : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ c s : ℝ, |s| = 1 → ∃ χ : ℝ × ℝ → ℝ,
    IsCutoff M χ ∧ (∀ z, 0 ≤ s * (z.2 - c) → χ z = 1) ∧
      ∀ z, s * (z.2 - c) ≤ -(3 / 4) → χ z = 0 := by
  obtain ⟨M, hM⟩ := exists_abs_deriv_profile_le
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine ⟨ENNReal.ofReal (8 * (4 * M) ^ 2 + 2 * (4 * M)), ENNReal.ofReal_ne_top, fun c s hs => ?_⟩
  have hff : ContDiff ℝ 1 fun t : ℝ => profile (4 * (s * (t - c)) + 4) :=
    contDiff_profile.comp (by fun_prop)
  have hder (t : ℝ) : deriv (fun t : ℝ => profile (4 * (s * (t - c)) + 4)) t =
      deriv profile (4 * (s * (t - c)) + 4) * (4 * s) := by
    have h1 : HasDerivAt (fun t : ℝ => 4 * (s * (t - c)) + 4) (4 * s) t := by
      simpa using ((((hasDerivAt_id t).sub_const c).const_mul s).const_mul 4).add_const 4
    exact (((contDiff_profile.differentiable one_ne_zero) _).hasDerivAt.comp t h1).deriv
  have hfd := fun z => (hasFDerivAt_comp_snd hff z).fderiv
  refine ⟨_, (isCutoff_of_box (χ := fun z => profile (4 * (s * (z.2 - c)) + 4)) (b := (0, c))
    (R := 1) (N := 4 * M) (hff.comp contDiff_snd) (fun z => profile_mem _) one_pos (by positivity)
    (fun z => ?_) fun z hz hzb => ?_).one_sub, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hfd]
    simp only [hder, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_zero, abs_zero,
      div_one, mul_one, abs_mul, hs, abs_of_pos (four_pos (α := ℝ))]
    exact ⟨by positivity, by linarith [hM (4 * (s * (z.2 - c)) + 4)]⟩
  · have h1 : 1 < |s * (z.2 - c)| := by
      by_contra! h0
      rw [abs_mul, hs, one_mul] at h0
      refine hzb (mem_closedBall.2 (max_le ?_ h0))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hz.1.1]
      exact hz.1.2
    rw [hfd, hder, deriv_profile_eq_zero, zero_mul, zero_smul]
    rcases lt_abs.1 h1 with h1 | h1
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rw [profile_eq_zero (by linarith), sub_zero]
  · rw [profile_eq_one (by linarith), sub_self]

/-- **Cut-off functions that vanish near a point**, with one bound for all radii. -/
theorem exists_isCutoff_point : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ (b : ℝ × ℝ) (r : ℝ), 0 < r →
    ∃ χ : ℝ × ℝ → ℝ, IsCutoff M χ ∧ (∀ z ∈ closedBall b (3 / 2 * r), χ z = 0) ∧
      ∀ z ∉ ball b (2 * r), χ z = 1 := by
  obtain ⟨N, hN, h⟩ := exists_plateau (a := 3 / 2) (b := 2) (by norm_num) (by norm_num)
  refine ⟨ENNReal.ofReal (8 * N ^ 2 + 2 * N), ENNReal.ofReal_ne_top, fun b r hr => ?_⟩
  obtain ⟨f, hf, hf1, hf₁, hf₀, hd⟩ := h r hr
  have hf' (c : ℝ) : ContDiff ℝ 1 fun t => f (t - c) := hf.comp (by fun_prop)
  have hder (z : ℝ × ℝ) : fderiv ℝ (fun z : ℝ × ℝ => f (z.1 - b.1) * f (z.2 - b.2)) z =
      f (z.1 - b.1) • (deriv f (z.2 - b.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) +
        f (z.2 - b.2) • (deriv f (z.1 - b.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) := by
    have h1 := hasFDerivAt_comp_fst (hf' b.1) z
    have h2 := hasFDerivAt_comp_snd (hf' b.2) z
    rw [deriv_comp_sub_const] at h1 h2
    exact (h1.mul h2).fderiv
  refine ⟨_, (isCutoff_of_box (χ := fun z => f (z.1 - b.1) * f (z.2 - b.2)) (b := b) (R := 2 * r)
    (N := N) (((hf' b.1).comp contDiff_fst).mul ((hf' b.2).comp contDiff_snd))
    (fun z => ⟨mul_nonneg (hf1 _).1 (hf1 _).1, mul_le_one₀ (hf1 _).2 (hf1 _).1 (hf1 _).2⟩)
    (by positivity) hN (fun z => ?_) fun z _ hzb => ?_).one_sub, fun z hz => ?_, fun z hz => ?_⟩
  · have key (s t : ℝ) : |f s * deriv f t| ≤ N / (2 * r) := by
      rw [abs_mul, abs_of_nonneg (hf1 s).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 s).2).trans (hd t)
    rw [hder]
    exact ⟨by simpa [abs_mul] using key (z.2 - b.2) (z.1 - b.1),
      by simpa [abs_mul] using key (z.1 - b.1) (z.2 - b.2)⟩
  · have h1 : 2 * r < |z.1 - b.1| ∨ 2 * r < |z.2 - b.2| := by
      by_contra! h0
      exact hzb (mem_closedBall.2 (max_le h0.1 h0.2))
    rw [hder]
    rcases h1 with h1 | h1
    · rw [(hf₀ _ h1.le).1, (hf₀ _ h1.le).2]
      simp
    · rw [(hf₀ _ h1.le).1, (hf₀ _ h1.le).2]
      simp
  · have h1 : |z.1 - b.1| ≤ 3 / 2 * r := (le_max_left _ _).trans (mem_closedBall.1 hz)
    have h2 : |z.2 - b.2| ≤ 3 / 2 * r := (le_max_right _ _).trans (mem_closedBall.1 hz)
    rw [hf₁ _ h1, hf₁ _ h2, mul_one, sub_self]
  · have h1 : 2 * r ≤ |z.1 - b.1| ∨ 2 * r ≤ |z.2 - b.2| := by
      by_contra! h0
      exact hz (mem_ball.2 (max_lt h0.1 h0.2))
    rcases h1 with h1 | h1
    · rw [(hf₀ _ h1).1, zero_mul, sub_zero]
    · rw [(hf₀ _ h1).1, mul_zero, sub_zero]

end SeidelSmith
