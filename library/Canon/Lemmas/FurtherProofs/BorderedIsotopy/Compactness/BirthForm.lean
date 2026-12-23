/-
A one-form of the plane that is exact on a moving graph and vanishes on a line.
-/
import Canon.Lemmas.FloerAnalysis.CPT.PlanarCurl
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.DiscComplement
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The form of a birth

Let the graph of `g (t) f` move in the plane.  There is a form `A dx` with compact support whose
coefficient depends on `t`, which vanishes on the line of height one, is exact on the graph at each
time, and has there where the graph moves the derivative `-dx ∧ dy`.  For a map that follows an
orientation its pullback is up to small errors a bound for the energy in this part of the plane.

## Main results

* `BorderedFloer.Isotopy.exists_birthForm`.
-/

open scoped Topology ContDiff
open Set Filter FloerAnalysis.CPT MeasureTheory

noncomputable section

namespace BorderedFloer.Isotopy

/-- A smooth function with compact support and integral `a` that is equal to `b` on `[-m, m]`. -/
theorem exists_flat_of_integral (m a b : ℝ) : ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧
    (∃ R, ∀ x, R ≤ |x| → κ x = 0) ∧ (∀ x, |x| ≤ m → κ x = b) ∧ ∫ x, κ x = a := by
  set r := max m 1
  have hr : 0 < r := lt_max_of_lt_right one_pos
  let β : ContDiffBump (0 : ℝ) := ⟨r, r + 1, hr, by linarith⟩
  let γ : ContDiffBump (r + 2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  have hγ : ∀ x, 1 ≤ |x - (r + 2)| → γ.normed volume x = 0 := fun x hx => by
    rw [← Function.notMem_support, γ.support_normed_eq, Metric.mem_ball, Real.dist_eq, not_lt]
    exact hx
  have hβ : ∀ x, r + 1 ≤ |x| → β x = 0 := fun x hx =>
    β.zero_of_le_dist (by rwa [Real.dist_eq, sub_zero])
  refine ⟨fun x => b * β x + (a - b * ∫ x, β x) * γ.normed volume x,
    (contDiff_const.mul β.contDiff).add (contDiff_const.mul γ.contDiff_normed),
    ⟨r + 3, fun x hx => ?_⟩, fun x hx => ?_, ?_⟩
  · have h1 : 1 ≤ |x - (r + 2)| := by
      have := abs_sub_abs_le_abs_sub x (r + 2)
      rw [abs_of_pos (by linarith : 0 < r + 2)] at this
      linarith
    simp [hβ x (by linarith), hγ x h1]
  · have h0 : |x| ≤ r := hx.trans (le_max_left _ _)
    have h1 : 1 ≤ |x - (r + 2)| := by
      rw [abs_sub_comm]
      exact (by linarith [le_abs_self x] : (1 : ℝ) ≤ r + 2 - x).trans (le_abs_self _)
    have h2 : β x = 1 := β.one_of_mem_closedBall (by
      rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero])
    simp [h2, hγ x h1]
  · rw [integral_add (β.integrable.const_mul _) (γ.integrable_normed.const_mul _),
      integral_const_mul, integral_const_mul, γ.integral_normed]
    ring

/-- The primitive of a function with compact support and integral zero has compact support. -/
theorem exists_primitive {κ : ℝ → ℝ} (hκ : Continuous κ) {R : ℝ} (hR : ∀ x, R ≤ |x| → κ x = 0)
    (h0 : ∫ x, κ x = 0) : ∃ Φ : ℝ → ℝ, (∀ x, HasDerivAt Φ (κ x) x) ∧ ∀ x, R ≤ |x| → Φ x = 0 := by
  refine ⟨fun x => ∫ s in -R..x, κ s, fun x => (hκ.integral_hasStrictDerivAt (-R) x).hasDerivAt,
    fun x hx => ?_⟩
  show ∫ s in -R..x, κ s = 0
  rcases le_abs'.1 hx with h | h
  · rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => hR s ?_]
    · simp
    · rw [uIcc_of_ge h] at hs
      exact le_abs'.2 (.inl hs.2)
  · have hsub : Function.support κ ⊆ Ioc (-R) x := fun s hs => by
      have h1 := abs_lt.1 (not_le.1 fun h' => hs (hR s h'))
      exact ⟨h1.1, h1.2.le.trans h⟩
    rw [intervalIntegral.integral_eq_integral_of_support_subset hsub, h0]

/-- The sum of the squares of the derivatives in the two directions. -/
def gradNorm (L : ℂ →L[ℝ] ℂ) : ℝ := Complex.normSq (L 1) + Complex.normSq (L Complex.I)

theorem gradNorm_nonneg (L : ℂ →L[ℝ] ℂ) : 0 ≤ gradNorm L :=
  add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem gradNorm_le (L : ℂ →L[ℝ] ℂ) : gradNorm L ≤ 2 * ‖L‖ ^ 2 := by
  have h : ∀ v : ℂ, ‖v‖ = 1 → Complex.normSq (L v) ≤ ‖L‖ ^ 2 := fun v hv => by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [hv] using L.le_opNorm v) 2
  linarith [h 1 norm_one, h Complex.I Complex.norm_I, gradNorm.eq_1 L]

/-- The curl of the pullback of `A dx` by a map with derivative `L`. -/
def formCurl (A : ℂ × ℂ → ℝ) (q : ℂ × ℂ × (ℂ →L[ℝ] ℂ)) : ℝ :=
  fderiv ℝ A (q.1, q.2.1) (1, q.2.2 1) * (q.2.2 Complex.I).re -
    fderiv ℝ A (q.1, q.2.1) (Complex.I, q.2.2 Complex.I) * (q.2.2 1).re

/-- **The form of a birth.** -/
theorem exists_birthForm {m : ℝ} {f g : ℝ → ℝ} (hf : Continuous f)
    (hf0 : ∀ x, m ≤ |x| → f x = 0) (hfm : ∀ x, |f x| ≤ m) (hg : ContDiff ℝ ∞ g)
    (hg01 : ∀ t, |g t| ≤ 1) :
    ∃ (A : ℂ × ℂ → ℝ) (Φ₀ Φ₁ θ : ℂ → ℝ) (R C : ℝ), m ≤ R ∧ ContDiff ℝ ∞ A ∧ (∀ q, |A q| ≤ C) ∧
      (∀ z, ∀ y ∉ box R, A (z, y) = 0) ∧ (∀ z y, y.im = 1 → A (z, y) = 0) ∧
      ContDiff ℝ 1 Φ₀ ∧ ContDiff ℝ 1 Φ₁ ∧ (∀ y ∉ box R, Φ₀ y = 0 ∧ Φ₁ y = 0) ∧
      (∀ (t : ℝ) (y v : ℂ), y.im = g t * f y.re →
        A (t * Complex.I, y) * v.re = fderiv ℝ Φ₀ y v + g t * fderiv ℝ Φ₁ y v) ∧
      Continuous θ ∧ (∀ y, θ y ∈ Icc (0 : ℝ) 1) ∧ (∀ y ∈ box m, θ y = 0) ∧
      (∀ y ∉ box R, θ y = 0) ∧
      ∀ c > 0, ∃ c' > 0, ∃ K : ℝ, 0 ≤ K ∧ ∀ (z y : ℂ) (L : ℂ →L[ℝ] ℂ),
        (y ∈ box R → c * gradNorm L ≤ planeDet L) →
        (A (z, y) ≠ 0 ∨ y ∈ box m → c' * gradNorm L ≤
          formCurl A (z, y, L) + K * (θ y * gradNorm L + deriv g z.im ^ 2)) ∧
        0 ≤ formCurl A (z, y, L) + K * (θ y * gradNorm L + deriv g z.im ^ 2) := by
  obtain ⟨κ₀, hκ₀, ⟨R₀, hR₀⟩, hm₀, hi₀⟩ := exists_flat_of_integral (m + 2) 0 1
  obtain ⟨κ₂, hκ₂, ⟨R₂, hR₂⟩, hm₂, hi₂⟩ := exists_flat_of_integral (m + 2) (∫ x, f x) 0
  obtain ⟨β, hβ, ⟨R₁, hR₁⟩, hm₁, -⟩ := exists_flat_of_integral (m + 2) 0 1
  have hm : 0 ≤ m := (abs_nonneg _).trans (hfm 0)
  obtain ⟨r, hr, hr₀, hr₁, hr₂⟩ : ∃ r, m + 2 ≤ r ∧ R₀ < r ∧ R₁ < r ∧ R₂ < r := by
    refine ⟨|m| + |R₀| + |R₁| + |R₂| + 2, ?_, ?_, ?_, ?_⟩ <;>
      linarith [le_abs_self m, le_abs_self R₀, le_abs_self R₁, le_abs_self R₂, abs_nonneg m,
        abs_nonneg R₀, abs_nonneg R₁, abs_nonneg R₂]
  set η : ℝ → ℝ := fun y => β y * (1 - y)
  have hη : ContDiff ℝ ∞ η := hβ.mul (contDiff_const.sub contDiff_id)
  have hηr : ∀ y, r ≤ |y| → η y = 0 := fun y hy => by
    simp only [η]; rw [hR₁ y (hr₁.le.trans hy), zero_mul]
  have hκ₀r : ∀ y, r ≤ |y| → κ₀ y = 0 := fun y hy => hR₀ y (hr₀.le.trans hy)
  have hκ₂r : ∀ y, r ≤ |y| → κ₂ y = 0 := fun y hy => hR₂ y (hr₂.le.trans hy)
  obtain ⟨Φ₀, hΦ₀, hΦ₀r⟩ := exists_primitive hκ₀.continuous hκ₀r hi₀
  obtain ⟨Φ₁, hΦ₁, hΦ₁r⟩ := exists_primitive (κ := fun x => κ₂ x - f x) (R := r)
    (hκ₂.continuous.sub hf) (fun x hx => by rw [hκ₂r x hx, hf0 x (by linarith), sub_zero]) (by
      rw [integral_sub ?_ ?_, hi₂, sub_self]
      · exact hκ₂.continuous.integrable_of_hasCompactSupport (.intro (isCompact_closedBall 0 r)
          fun x hx => hκ₂r x (by simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 hx)).le))
      · exact hf.integrable_of_hasCompactSupport (.intro (isCompact_closedBall 0 r)
          fun x hx => hf0 x (by
            have := (not_le.1 (mt mem_closedBall_zero_iff.2 hx)).le
            rw [Real.norm_eq_abs] at this
            linarith)))
  have hβ1 : ∀ y, |y| ≤ m + 1 → β =ᶠ[𝓝 y] fun _ => 1 := fun y hy => by
    filter_upwards [continuous_abs.continuousAt.eventually_lt_const
      (show |y| < m + 2 by linarith)] with w hw using hm₁ w hw.le
  -- the derivative of a product
  have hprod : ∀ {Φ κ : ℝ → ℝ}, (∀ x, HasDerivAt Φ (κ x) x) → ∀ y : ℂ, HasFDerivAt
      (fun y : ℂ => Φ y.re * β y.im) ((Φ y.re • (deriv β y.im • Complex.imCLM)) +
        (β y.im • (κ y.re • Complex.reCLM))) y := fun {Φ κ} hΦ y => by
    have h1 : HasFDerivAt (fun y : ℂ => Φ y.re) (κ y.re • Complex.reCLM) y :=
      (hΦ y.re).comp_hasFDerivAt y Complex.reCLM.hasFDerivAt
    have h2 : HasFDerivAt (fun y : ℂ => β y.im) (deriv β y.im • Complex.imCLM) y :=
      ((hβ.differentiable (by simp) y.im).hasDerivAt).comp_hasFDerivAt y Complex.imCLM.hasFDerivAt
    exact h1.mul h2
  have hC1 : ∀ {Φ κ : ℝ → ℝ}, (∀ x, HasDerivAt Φ (κ x) x) → Continuous κ →
      ContDiff ℝ 1 fun y : ℂ => Φ y.re * β y.im := fun {Φ κ} hΦ hκ => by
    have h1 : ContDiff ℝ 1 Φ := contDiff_one_iff_deriv.2 ⟨fun x => (hΦ x).differentiableAt, by
      rwa [show deriv Φ = κ from funext fun x => (hΦ x).deriv]⟩
    exact (h1.comp Complex.reCLM.contDiff).mul ((hβ.of_le (by simp)).comp Complex.imCLM.contDiff)
  have hbd : ∀ {F : ℝ → ℝ}, Continuous F → (∀ y, r ≤ |y| → F y = 0) → ∃ C, 0 ≤ C ∧ ∀ y, |F y| ≤ C :=
    fun {F} hF hFr => by
      obtain ⟨C, hC⟩ :=
        (isCompact_closedBall (0 : ℝ) r).exists_bound_of_continuousOn hF.continuousOn
      refine ⟨max C 0, le_max_right _ _, fun y => ?_⟩
      by_cases hy : y ∈ Metric.closedBall (0 : ℝ) r
      · exact (hC y hy).trans (le_max_left _ _)
      · rw [hFr y (by simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 hy)).le), abs_zero]
        exact le_max_right _ _
  have hη'r : ∀ y, r ≤ |y| → deriv η y = 0 := fun y hy => by
    have h1 : η =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [continuous_abs.continuousAt.eventually_const_lt (hr₁.trans_le hy)] with w hw
      simp only [η]
      rw [hR₁ w hw.le, zero_mul]
    rw [h1.deriv_eq, deriv_const]
  obtain ⟨C₀, hC₀, hκ₀b⟩ := hbd hκ₀.continuous hκ₀r
  obtain ⟨C₂, hC₂, hκ₂b⟩ := hbd hκ₂.continuous hκ₂r
  obtain ⟨Cη, hCη, hηb⟩ := hbd hη.continuous hηr
  obtain ⟨C', hC', hη'b⟩ := hbd (hη.continuous_deriv (by simp)) hη'r
  set ν : ℂ → ℝ := fun y => max |y.re| |y.im|
  have hν : Continuous ν := by fun_prop
  have hbox : ∀ y R, y ∈ box R ↔ ν y ≤ R := fun y R => max_le_iff.symm
  set A : ℂ × ℂ → ℝ := fun q => (κ₀ q.2.re + g q.1.im * κ₂ q.2.re) * η q.2.im with hA
  have hout : ∀ y : ℂ, r < ν y → r ≤ |y.re| ∨ r ≤ |y.im| := fun y hy =>
    (lt_max_iff.1 hy).imp le_of_lt le_of_lt
  have hA0 : ∀ z y, r < ν y → A (z, y) = 0 := fun z y hy => by
    rcases hout y hy with h | h
    · simp [hA, hκ₀r _ h, hκ₂r _ h]
    · simp [hA, hηr _ h]
  refine ⟨A, fun y => Φ₀ y.re * β y.im, fun y => Φ₁ y.re * β y.im,
    fun y => min 1 (max 0 (ν y - m)) * max 0 (min 1 (r + 1 - ν y)), r + 1,
    (C₀ + C₂) * Cη, by linarith, ?_, fun q => ?_, fun z y hy => ?_, fun z y hy => ?_,
    hC1 hΦ₀ hκ₀.continuous, hC1 hΦ₁ (hκ₂.continuous.sub hf), fun y hy => ?_, fun t y v hy => ?_,
    by fun_prop, fun y => ?_, fun y hy => ?_, fun y hy => ?_, fun c hc => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.2.re := Complex.reCLM.contDiff.comp contDiff_snd
    have h2 : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.2.im := Complex.imCLM.contDiff.comp contDiff_snd
    have h3 : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.1.im := Complex.imCLM.contDiff.comp contDiff_fst
    exact ((hκ₀.comp h1).add ((hg.comp h3).mul (hκ₂.comp h1))).mul (hη.comp h2)
  · rw [hA, abs_mul]
    gcongr
    · refine (abs_add_le _ _).trans (add_le_add (hκ₀b _) ?_)
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg01 _)).trans (hκ₂b _)
    · exact hηb _
  · exact hA0 z y (by rw [hbox, not_le] at hy; linarith)
  · simp [hA, hy, η]
  · rcases hout y (by rw [hbox, not_le] at hy; linarith) with h | h
    · simp [hΦ₀r _ h, hΦ₁r _ h]
    · simp [hR₁ _ (hr₁.le.trans h)]
  · have h1 : |y.im| ≤ m := by
      rw [hy, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg01 _)).trans (hfm _)
    have h2 := hβ1 y.im (by linarith)
    rw [(hprod hΦ₀ y).fderiv, (hprod hΦ₁ y).fderiv, h2.deriv_eq, h2.self_of_nhds, deriv_const]
    have h3 : κ₀ y.re + g t * κ₂ y.re - (κ₀ y.re + g t * κ₂ y.re) * y.im =
        κ₀ y.re + g t * (κ₂ y.re - f y.re) := by
      by_cases hx : |y.re| ≤ m
      · rw [hm₀ _ (by linarith), hm₂ _ (by linarith), hy]
        ring
      · rw [hy, hf0 _ (not_le.1 hx).le]
        ring
    simp only [hA, η, h2.self_of_nhds]
    simp
    linear_combination v.re * h3
  · constructor
    · positivity
    · exact mul_le_one₀ (min_le_left _ _) (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))
  · rw [hbox] at hy
    show min 1 (max 0 (ν y - m)) * _ = 0
    rw [max_eq_left (by linarith), min_eq_right zero_le_one, zero_mul]
  · rw [hbox, not_le] at hy
    show _ * max 0 (min 1 (r + 1 - ν y)) = 0
    rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
  -- the curl
  have hcurl : ∀ z y L, formCurl A (z, y, L) =
      -((κ₀ y.re + g z.im * κ₂ y.re) * deriv η y.im) * planeDet L -
        deriv g z.im * (κ₂ y.re * η y.im) * (L 1).re := fun z y L => by
    have h1 : ∀ {F : ℝ → ℝ}, ContDiff ℝ ∞ F → ∀ x, HasDerivAt F (deriv F x) x :=
      fun hF x => (hF.differentiable (by simp) x).hasDerivAt
    have hre : HasFDerivAt (fun q : ℂ × ℂ => q.2.re)
        (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z, y) :=
      Complex.reCLM.hasFDerivAt.comp (z, y) hasFDerivAt_snd
    have him : HasFDerivAt (fun q : ℂ × ℂ => q.2.im)
        (Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (z, y) :=
      Complex.imCLM.hasFDerivAt.comp (z, y) hasFDerivAt_snd
    have ht : HasFDerivAt (fun q : ℂ × ℂ => q.1.im)
        (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)) (z, y) :=
      Complex.imCLM.hasFDerivAt.comp (z, y) hasFDerivAt_fst
    have hd := (((h1 hκ₀ y.re).comp_hasFDerivAt (z, y) hre).add
      (((h1 hg z.im).comp_hasFDerivAt (z, y) ht).mul
        ((h1 hκ₂ y.re).comp_hasFDerivAt (z, y) hre))).mul
      ((h1 hη y.im).comp_hasFDerivAt (z, y) him)
    have hd' : HasFDerivAt A _ (z, y) := hd
    simp only [formCurl, hd'.fderiv, planeDet]
    simp
    ring
  refine ⟨min c 1, lt_min hc one_pos, (C₀ + C₂) * C' + C₂ * Cη + 1, by positivity,
    fun z y L hL => ?_⟩
  set N := gradNorm L
  have hN : 0 ≤ N := gradNorm_nonneg L
  set a := deriv g z.im
  set θ : ℝ := min 1 (max 0 (ν y - m)) * max 0 (min 1 (r + 1 - ν y))
  have hθ : 0 ≤ θ := by positivity
  have hK : 0 ≤ (C₀ + C₂) * C' + C₂ * Cη + 1 := by positivity
  rcases le_or_gt (ν y) (m + 1) with h1 | h1
  · have h2 : β =ᶠ[𝓝 y.im] fun _ => 1 := hβ1 _ ((le_max_right _ _).trans h1)
    have h3 : deriv η y.im = -1 := by
      have : η =ᶠ[𝓝 y.im] fun w => 1 - w := by
        filter_upwards [h2] with w hw
        simp only [η, hw, one_mul]
      rw [this.deriv_eq]
      simp
    have h4 : |y.re| ≤ m + 2 := ((le_max_left _ _).trans h1).trans (by linarith)
    have h5 : min c 1 * N ≤ formCurl A (z, y, L) := by
      rw [hcurl, hm₀ _ h4, hm₂ _ h4, h3]
      have := hL ((hbox _ _).2 (by linarith))
      nlinarith [min_le_left c 1]
    have h6 : 0 ≤ min c 1 * N := mul_nonneg (le_min hc.le zero_le_one) hN
    have h7 : 0 ≤ ((C₀ + C₂) * C' + C₂ * Cη + 1) * (θ * N + a ^ 2) := by positivity
    exact ⟨fun _ => by linarith, by linarith⟩
  rcases le_or_gt (ν y) r with h2 | h2
  · have hθ1 : θ = 1 := by
      simp only [θ]
      rw [min_eq_left (le_max_of_le_right (by linarith)), min_eq_left (by linarith),
        max_eq_right zero_le_one, one_mul]
    have hdet : |planeDet L| ≤ N := by
      simp only [planeDet, N, gradNorm, Complex.normSq_apply]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg ((L 1).re - (L Complex.I).im),
        sq_nonneg ((L 1).re + (L Complex.I).im), sq_nonneg ((L 1).im - (L Complex.I).re),
        sq_nonneg ((L 1).im + (L Complex.I).re)]
    have hk : |(κ₀ y.re + g z.im * κ₂ y.re) * deriv η y.im| ≤ (C₀ + C₂) * C' := by
      rw [abs_mul]
      gcongr
      · refine (abs_add_le _ _).trans (add_le_add (hκ₀b _) ?_)
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hg01 _)).trans (hκ₂b _)
      · exact hη'b _
    have hq : |κ₂ y.re * η y.im| ≤ C₂ * Cη := by
      rw [abs_mul]
      gcongr
      · exact hκ₂b _
      · exact hηb _
    have hre : |a * (L 1).re| ≤ N + a ^ 2 := by
      have h3 : (L 1).re ^ 2 ≤ N := by
        simp only [N, gradNorm, Complex.normSq_apply]
        nlinarith [sq_nonneg (L 1).im, sq_nonneg (L Complex.I).re, sq_nonneg (L Complex.I).im]
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (a - (L 1).re), sq_nonneg (a + (L 1).re)]
    have h3 : N ≤ formCurl A (z, y, L) + ((C₀ + C₂) * C' + C₂ * Cη + 1) * (θ * N + a ^ 2) := by
      rw [hcurl, hθ1]
      have e1 : |(κ₀ y.re + g z.im * κ₂ y.re) * deriv η y.im * planeDet L| ≤
          (C₀ + C₂) * C' * N := by
        rw [abs_mul]
        gcongr
      have e2 : |κ₂ y.re * η y.im * (a * (L 1).re)| ≤ C₂ * Cη * (N + a ^ 2) := by
        rw [abs_mul]
        gcongr
      have e3 : 0 ≤ (C₀ + C₂) * C' * a ^ 2 := by positivity
      nlinarith [(abs_le.1 e1).2, (abs_le.1 e2).2, sq_nonneg a]
    exact ⟨fun _ => (mul_le_of_le_one_left hN (min_le_right _ _)).trans h3, hN.trans h3⟩
  · have h3 : formCurl A (z, y, L) = 0 := by
      rw [hcurl]
      rcases hout y h2 with h | h
      · simp [hκ₀r _ h, hκ₂r _ h]
      · simp [hηr _ h, hη'r _ h]
    refine ⟨fun h => ?_, by rw [h3]; positivity⟩
    rcases h with h | h
    · exact (h (hA0 z y h2)).elim
    · rw [hbox] at h
      linarith

end BorderedFloer.Isotopy
