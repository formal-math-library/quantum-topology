/-
The energy of almost holomorphic maps of the disc to the strip.
-/
import Canon.Lemmas.FloerTheory.BorderedNice.Compactness.MaximumPrinciple
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# The energy bound

An almost holomorphic map of the disc to the strip has, against the square of a cut-off, energy at
most a multiple of the Dirichlet integral of the cut-off, as soon as its real part tends to one of
`0` and `1` at the circle within the support.  Neither the height of the map nor its derivatives at
the circle enter.

## Main results

* `FloerTheory.BorderedNice.exists_collar`: the real part near the circle.
* `FloerTheory.BorderedNice.lintegral_sq_mul_energy_le`: the bound.
-/

open Set MeasureTheory Filter Topology Metric

noncomputable section

namespace FloerTheory.BorderedNice

/-- Where the real part tends to `c` at the points of the circle in a closed set, it is close to `c`
near the circle on that set. -/
theorem exists_collar {f : ℂ → ℂ} {T : Set ℂ} (hT : IsClosed T) {c : ℝ}
    (hedge : ∀ y ∈ sphere (0 : ℂ) 1 ∩ T,
      Tendsto (fun z => (f z).re) (𝓝[ball 0 1] y) (𝓝 c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r < 1, ∀ z ∈ ball (0 : ℂ) 1 ∩ T, r ≤ ‖z‖ → |(f z).re - c| < ε := by
  set A : Set ℂ := {z ∈ ball (0 : ℂ) 1 ∩ T | ε ≤ |(f z).re - c|}
  have hA : closure A ⊆ ball 0 1 := fun y hy => by
    have hy' : y ∈ closedBall (0 : ℂ) 1 ∩ T :=
      closure_minimal (s := A) (t := closedBall 0 1 ∩ T)
        (fun z hz => ⟨ball_subset_closedBall hz.1.1, hz.1.2⟩)
        (isClosed_closedBall.inter hT) hy
    rcases (mem_closedBall_zero_iff.1 hy'.1).lt_or_eq with h | h
    · exact mem_ball_zero_iff.2 h
    obtain ⟨N, hN, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
      ((hedge y ⟨mem_sphere_zero_iff_norm.2 h, hy'.2⟩).eventually (ball_mem_nhds c hε))
    obtain ⟨z, hzN, hzA⟩ := mem_closure_iff_nhds.1 hy N hN
    exact absurd (hzA.2.trans_lt (hsub ⟨hzN, hzA.1.1⟩)) (lt_irrefl _)
  obtain ⟨r, hr, hsub⟩ := exists_lt_subset_ball isClosed_closure hA
  exact ⟨r, hr, fun z hz hzr => not_le.1 fun h =>
    (mem_ball_zero_iff.1 (hsub (subset_closure ⟨hz, h⟩))).not_ge hzr⟩

/-- **The energy bound.**  Against the square of a cut-off the energy is at most a multiple of the
Dirichlet integral of the cut-off. -/
theorem lintegral_sq_mul_energy_le {f : ℂ → ℂ} (hf : ContDiffOn ℝ 2 f (ball 0 1))
    (hA : ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ f z Complex.I - Complex.I * fderiv ℝ f z 1‖ ≤
      1 / 4 * ‖fderiv ℝ f z 1‖)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hre : ∀ z ∈ ball (0 : ℂ) 1 ∩ tsupport φ, (f z).re ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : c = 0 ∨ c = 1)
    (hedge : ∀ y ∈ sphere (0 : ℂ) 1 ∩ tsupport φ,
      Tendsto (fun z => (f z).re) (𝓝[ball 0 1] y) (𝓝 c)) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (φ z ^ 2 * ‖fderiv ℝ f z 1‖ ^ 2) ≤
      ENNReal.ofReal (256 * ∫ z, ‖fderiv ℝ φ z‖ ^ 2) := by
  set Ω : Set ℂ := ball 0 1
  have hΩ : IsOpen Ω := isOpen_ball
  set s : ℝ := 1 - 2 * c
  have hs : s = 1 ∨ s = -1 := by rcases hc with h | h <;> simp [s, h]; norm_num
  have hu : ∀ z ∈ Ω, φ z ≠ 0 → s * ((f z).re - c) ∈ Icc (0 : ℝ) 1 := fun z hz hne => by
    obtain ⟨h1, h2⟩ := hre z ⟨hz, subset_tsupport φ hne⟩
    rcases hc with h | h <;> simp only [s, h, mem_Icc] <;> constructor <;> linarith
  have hd : ∀ z ∈ Ω, DifferentiableAt ℝ f z := fun z hz =>
    (hf.contDiffAt (hΩ.mem_nhds hz)).differentiableAt two_ne_zero
  set P : ℂ → ℝ := fun z => ‖fderiv ℝ f z 1‖
  set J : ℂ → ℝ := fun z => jacobian (fderiv ℝ f z)
  have hJc : ContinuousOn J Ω := continuousOn_jacobian hΩ (hf.of_le one_le_two)
  have hac : ContinuousOn (fun z => s * ((f z).re - c)) Ω :=
    continuousOn_const.mul ((Complex.continuous_re.comp_continuousOn hf.continuousOn).sub
      continuousOn_const)
  have hD : Continuous fun z => ‖fderiv ℝ φ z‖ ^ 2 := (hφ.continuous_fderiv one_ne_zero).norm.pow 2
  have hDi : Integrable fun z => ‖fderiv ℝ φ z‖ ^ 2 :=
    hD.integrable_of_hasCompactSupport
      ((hφc.fderiv ℝ).comp_left (g := fun A : ℂ →L[ℝ] ℝ => ‖A‖ ^ 2) (by simp))
  -- the bound for one parameter of the cut-off
  set h : ℝ → ℂ → ℝ := fun ε z => softRampDeriv ε (s * ((f z).re - c)) * φ z ^ 2 * J z
  have hbound : ∀ ε > 0, ∫⁻ z in Ω, ENNReal.ofReal (2 * h ε z) ≤
      ENNReal.ofReal (256 * ∫ z, ‖fderiv ℝ φ z‖ ^ 2) := by
    intro ε hε
    obtain ⟨r, hr1, hr⟩ := exists_collar (isClosed_tsupport φ) hedge hε
    set K : Set ℂ := closedBall 0 r ∩ tsupport φ
    have hK : IsCompact K := (isCompact_closedBall _ _).inter_right (isClosed_tsupport φ)
    have hKΩ : K ⊆ Ω := inter_subset_left.trans (closedBall_subset_ball hr1)
    have hsub : ∀ z ∈ Ω, φ z ^ 2 ≠ 0 → ε < s * ((f z).re - c) → z ∈ K := fun z hz hne hlt => by
      have hzT : z ∈ tsupport φ := subset_tsupport φ fun h0 => hne (by simp [h0])
      refine ⟨mem_closedBall_zero_iff.2 (not_lt.1 fun h => ?_), hzT⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 (hr z ⟨hz, hzT⟩ h.le)
      rcases hs with hs' | hs' <;> rw [hs'] at hlt <;> linarith
    have hzero : ∀ z ∈ Ω, z ∉ K → φ z = 0 ∨ (softRamp ε (s * ((f z).re - c)) = 0 ∧
        softRampDeriv ε (s * ((f z).re - c)) = 0) := fun z hz hzK => by
      by_cases h0 : φ z = 0
      · exact .inl h0
      · have hle := not_lt.1 fun h => hzK (hsub z hz (pow_ne_zero 2 h0) h)
        exact .inr ⟨softRamp_eq_zero hle, softRampDeriv_eq_zero hε hle⟩
    set B : ℂ → ℝ := fun z => softRamp ε (s * ((f z).re - c)) *
      (fderiv ℝ (fun v => φ v ^ 2) z 1 * (fderiv ℝ f z Complex.I).im -
        fderiv ℝ (fun v => φ v ^ 2) z Complex.I * (fderiv ℝ f z 1).im)
    have hφd : ∀ z v, fderiv ℝ (fun y => φ y ^ 2) z v = 2 * φ z * fderiv ℝ φ z v := fun z v => by
      rw [(((hφ.differentiable one_ne_zero) z).hasFDerivAt.pow 2).fderiv]
      simp
    have hfv : ∀ v, ContinuousOn (fun z => (fderiv ℝ f z v).im) Ω := fun v =>
      Complex.continuous_im.comp_continuousOn
        ((hf.continuousOn_fderiv_of_isOpen hΩ one_le_two).clm_apply continuousOn_const)
    have hφv : ∀ v, Continuous fun z => fderiv ℝ (fun y => φ y ^ 2) z v := fun v =>
      ((hφ.pow 2).continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hBc : ContinuousOn B Ω := ((contDiff_softRamp hε).continuous.comp_continuousOn hac).mul
      (((hφv 1).continuousOn.mul (hfv Complex.I)).sub
        ((hφv Complex.I).continuousOn.mul (hfv 1)))
    have hhc : ContinuousOn (h ε) Ω :=
      (((continuous_softRampDeriv hε).comp_continuousOn hac).mul
        (hφ.continuous.pow 2).continuousOn).mul hJc
    have hi : ∀ g : ℂ → ℝ, ContinuousOn g Ω → (∀ z ∈ Ω, z ∉ K → g z = 0) → IntegrableOn g Ω :=
      fun g hg hg0 => ((hg.mono hKΩ).integrableOn_compact hK).of_forall_sdiff_eq_zero
        hΩ.measurableSet fun z hz => hg0 z hz.1 hz.2
    have hB0 : ∀ z ∈ Ω, z ∉ K → B z = 0 := fun z hz hzK => by
      rcases hzero z hz hzK with h0 | h0
      · simp [B, hφd, h0]
      · simp [B, h0.1]
    have hh0 : ∀ z ∈ Ω, z ∉ K → h ε z = 0 := fun z hz hzK => by
      rcases hzero z hz hzK with h0 | h0
      · simp [h, h0]
      · simp [h, h0.2]
    have hnonneg : ∀ z ∈ Ω, 0 ≤ h ε z := fun z hz => mul_nonneg
      (mul_nonneg (softRampDeriv_mem_Icc hε _).1 (sq_nonneg _)) (jacobian_nonneg (hA z hz))
    have hpt : ∀ z ∈ Ω, |B z| ≤ h ε z / 2 + 64 * ‖fderiv ℝ φ z‖ ^ 2 := by
      intro z hz
      by_cases hne : φ z = 0
      · simp only [B, hφd, hne, mul_zero, zero_mul, sub_self, abs_zero]
        have := hnonneg z hz
        positivity
      set D := ‖fderiv ℝ φ z‖
      set q := softRampDeriv ε (s * ((f z).re - c))
      have hq := softRampDeriv_mem_Icc hε (s * ((f z).re - c))
      have hq' : |softRamp ε (s * ((f z).re - c))| ≤ q :=
        (abs_of_nonneg (softRamp_nonneg hε _)).trans_le (softRamp_le_deriv hε (hu z hz hne).2)
      have h1 : |fderiv ℝ φ z 1| ≤ D := by simpa using (fderiv ℝ φ z).le_opNorm 1
      have hI : |fderiv ℝ φ z Complex.I| ≤ D := by simpa using (fderiv ℝ φ z).le_opNorm Complex.I
      have hb1 : |(fderiv ℝ f z 1).im| ≤ P z := Complex.abs_im_le_norm _
      have hbI : |(fderiv ℝ f z Complex.I).im| ≤ 3 * P z :=
        (Complex.abs_im_le_norm _).trans
          (by simpa using norm_apply_le_three_mul (hA z hz) Complex.I)
      have hP0 : 0 ≤ P z := norm_nonneg _
      have hJ : P z ^ 2 ≤ 2 * J z := norm_sq_le_two_mul_jacobian (hA z hz)
      have hB : |B z| ≤ q * (8 * |φ z| * D * P z) := by
        rw [show |B z| = |softRamp ε (s * ((f z).re - c))| *
          |2 * φ z * (fderiv ℝ φ z 1 * (fderiv ℝ f z Complex.I).im -
            fderiv ℝ φ z Complex.I * (fderiv ℝ f z 1).im)| by
            simp only [B, hφd, abs_mul]; congr 1; rw [← abs_two, ← abs_mul, ← abs_mul]; ring_nf]
        refine mul_le_mul hq' ?_ (abs_nonneg _) hq.1
        rw [abs_mul, abs_mul, abs_two]
        have : |fderiv ℝ φ z 1 * (fderiv ℝ f z Complex.I).im -
            fderiv ℝ φ z Complex.I * (fderiv ℝ f z 1).im| ≤ D * (3 * P z) + D * P z := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
          · exact mul_le_mul h1 hbI (abs_nonneg _) (norm_nonneg _)
          · exact mul_le_mul hI hb1 (abs_nonneg _) (norm_nonneg _)
        nlinarith [abs_nonneg (φ z)]
      have key : 8 * |φ z| * D * P z ≤ φ z ^ 2 * J z / 2 + 64 * D ^ 2 := by
        nlinarith [sq_nonneg (|φ z| * P z / 2 - 8 * D), sq_abs (φ z), sq_nonneg (φ z)]
      calc |B z| ≤ q * (φ z ^ 2 * J z / 2 + 64 * D ^ 2) :=
            hB.trans (mul_le_mul_of_nonneg_left key hq.1)
        _ ≤ h ε z / 2 + 64 * D ^ 2 := by
            simp only [h]
            nlinarith [hq.2, sq_nonneg D]
    have hint := setIntegral_ramp_eq_zero hΩ hf (hφ.pow 2).contDiffOn hε hK hKΩ hsub
    have hint' : s * ∫ z in Ω, h ε z = -∫ z in Ω, B z := by
      rw [eq_neg_iff_add_eq_zero, ← integral_const_mul,
        ← integral_add ((hi _ hhc hh0).const_mul s) (hi _ hBc hB0), ← hint]
      refine setIntegral_congr_fun hΩ.measurableSet fun z _ => ?_
      simp only [h, B, J]
      ring
    have hI0 : 0 ≤ ∫ z in Ω, h ε z := setIntegral_nonneg hΩ.measurableSet hnonneg
    have hI1 : ∫ z in Ω, h ε z ≤ ∫ z in Ω, |B z| := by
      refine le_trans ?_ (abs_integral_le_integral_abs (f := B))
      rw [← abs_neg (∫ z in Ω, B z), ← hint', abs_mul,
        show |s| = 1 by rcases hs with h | h <;> simp [h], one_mul]
      exact le_abs_self _
    have hI2 : ∫ z in Ω, |B z| ≤ (∫ z in Ω, h ε z) / 2 + 64 * ∫ z, ‖fderiv ℝ φ z‖ ^ 2 := by
      calc ∫ z in Ω, |B z| ≤ ∫ z in Ω, (h ε z / 2 + 64 * ‖fderiv ℝ φ z‖ ^ 2) :=
            setIntegral_mono_on (g := fun z => h ε z / 2 + 64 * ‖fderiv ℝ φ z‖ ^ 2)
              (hi _ hBc hB0).abs
              (Integrable.fun_add ((hi _ hhc hh0).div_const 2) (hDi.integrableOn.const_mul 64))
              hΩ.measurableSet hpt
        _ = (∫ z in Ω, h ε z) / 2 + 64 * ∫ z in Ω, ‖fderiv ℝ φ z‖ ^ 2 := by
            rw [integral_add ((hi _ hhc hh0).div_const 2) (hDi.integrableOn.const_mul 64),
              integral_div, integral_const_mul]
        _ ≤ _ := by
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (setIntegral_le_integral hDi
              (Eventually.of_forall fun z => sq_nonneg _)) (by norm_num))
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi _ hhc hh0).const_mul 2)
      ((ae_restrict_iff' hΩ.measurableSet).2
        (Eventually.of_forall fun z hz => mul_nonneg two_pos.le (hnonneg z hz))),
      integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  -- the parameter tends to zero
  set δ : ℕ → ℝ := fun n => 1 / (n + 1)
  have hδ0 : ∀ n, 0 < δ n := fun n => Nat.one_div_pos_of_nat
  have hlim : ∀ z ∈ Ω,
      Tendsto (fun n => h (δ n) z) atTop (𝓝 (φ z ^ 2 * J z)) := by
    intro z hz
    by_cases hne : φ z = 0
    · simp [h, hne]
    rcases (hu z hz hne).1.lt_or_eq with hpos | hzero
    · have := (((tendsto_softRampDeriv hpos).comp (tendsto_nhdsWithin_iff.2
        ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall hδ0⟩)).mul_const
        (φ z ^ 2)).mul_const (J z)
      rw [one_mul] at this
      exact this
    · have hmin : IsLocalMin (fun v => s * ((f v).re - c)) z := by
        filter_upwards [hΩ.mem_nhds hz, hφ.continuous.continuousAt.eventually_ne hne] with v hv hv'
          using hzero ▸ (hu v hv hv').1
      have hud : HasFDerivAt (fun v => s * ((f v).re - c))
          (s • Complex.reCLM.comp (fderiv ℝ f z)) z :=
        ((Complex.reCLM.hasFDerivAt.comp z (hd z hz).hasFDerivAt).sub_const c).const_mul s
      have hs0 : s ≠ 0 := by rcases hs with h | h <;> simp [h]
      have h0 := hmin.hasFDerivAt_eq_zero hud
      have h1 : ∀ v, (fderiv ℝ f z v).re = 0 := fun v => by
        simpa [hs0] using DFunLike.congr_fun h0 v
      have hJ0 : J z = 0 := by simp [J, jacobian, h1]
      simp [h, hJ0]
  have hmeas : ∀ n, AEMeasurable (fun z => ENNReal.ofReal (2 * h (δ n) z)) (volume.restrict Ω) :=
    fun n => ((continuousOn_const.mul ((((continuous_softRampDeriv (hδ0 n)).comp_continuousOn
      hac).mul (hφ.continuous.pow 2).continuousOn).mul hJc)).aemeasurable
        hΩ.measurableSet).ennreal_ofReal
  calc ∫⁻ z in Ω, ENNReal.ofReal (φ z ^ 2 * ‖fderiv ℝ f z 1‖ ^ 2)
      ≤ ∫⁻ z in Ω, liminf (fun n => ENNReal.ofReal (2 * h (δ n) z)) atTop := by
        refine lintegral_mono_ae ((ae_restrict_iff' hΩ.measurableSet).2
          (Eventually.of_forall fun z hz => ?_))
        have ht : Tendsto (fun n => ENNReal.ofReal (2 * h (δ n) z)) atTop
            (𝓝 (ENNReal.ofReal (2 * (φ z ^ 2 * J z)))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp ((hlim z hz).const_mul 2)
        rw [ht.liminf_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        calc φ z ^ 2 * ‖fderiv ℝ f z 1‖ ^ 2 ≤ φ z ^ 2 * (2 * J z) :=
              mul_le_mul_of_nonneg_left (norm_sq_le_two_mul_jacobian (hA z hz)) (sq_nonneg _)
          _ = 2 * (φ z ^ 2 * J z) := by ring
    _ ≤ liminf (fun n => ∫⁻ z in Ω, ENNReal.ofReal (2 * h (δ n) z)) atTop :=
        lintegral_liminf_le' hmeas
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun n => hbound _ (hδ0 n))

end FloerTheory.BorderedNice
