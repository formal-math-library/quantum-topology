/-
The smoothed sector as the region under a graph over a face.
-/
import Canon.Lemmas.HandleCalculus.Corner.Graph
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The smoothed sector under a graph

The slope of `graphFun` is less than `√3`, so the region above it, turned back to the sector
`[4π/3, 2π]`, is the region `t ≤ τ g` under a smooth graph over the line of the face at `0`; far
away `τ g` is `min 0 (√3 g)`.

## Main results

* `HandleCalculus.abs_deriv_graphFun_lt`: the slope.
* `HandleCalculus.exists_tiltedGraph`: the function `τ`.
-/

open Set Function Real Filter
open scoped ContDiff Topology

noncomputable section

namespace HandleCalculus

/-- The tangent of the turning ray lies between `0` and `1 / √3`. -/
theorem tan_rayAngle_mem (s : ℝ) : Real.tan (rayAngle s) ∈ Icc 0 (1 / √3) := by
  obtain ⟨h0, h1⟩ := rayAngle_mem s
  refine ⟨Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 (by linarith [Real.pi_pos]), ?_⟩
  rw [← Real.tan_pi_div_six]
  exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ h1

theorem graphFun_nonneg (u : ℝ) : 0 ≤ graphFun u :=
  mul_nonneg (abs_nonneg u) (tan_rayAngle_mem _).1

theorem sqrt_three_mul_graphFun_le (u : ℝ) : √3 * graphFun u ≤ |u| := by
  have h : √3 * Real.tan (rayAngle (rayLogInv (Real.log |u|))) ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact (tan_rayAngle_mem _).2
  rw [graphFun, mul_left_comm]
  exact mul_le_of_le_one_right (abs_nonneg u) h

/-- **The slope of the function is less than `√3`.** -/
theorem abs_deriv_graphFun_lt (u : ℝ) : |deriv graphFun u| < √3 := by
  rcases eq_or_ne u 0 with rfl | hu
  · rw [((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_).deriv, abs_zero]
    · positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with v hv
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hv
    exact graphFun_of_abs_le hv.le
  set s := rayLogInv (Real.log |u|) with hs
  set T := Real.tan (rayAngle s) with hT
  set A := deriv rayAngle s with hA
  have hc := cos_rayAngle_pos s
  have hd : deriv rayLog s = 1 - T * A := by
    rw [(hasDerivAt_rayLog s).deriv, hT, hA, Real.tan_eq_sin_div_cos]
    ring
  have hinv : HasDerivAt rayLogInv (deriv rayLog s)⁻¹ (Real.log u) :=
    HasDerivAt.of_local_left_inverse contDiff_rayLogInv.continuous.continuousAt
      (by rw [hs, Real.log_abs]; exact ((contDiff_rayLog.differentiable (by simp)) _).hasDerivAt)
      (deriv_rayLog_pos s).ne' (Eventually.of_forall rayLog_rayLogInv)
  have hI := hinv.comp u (Real.hasDerivAt_log hu)
  have hsu : rayLogInv (Real.log u) = s := by rw [hs, Real.log_abs]
  have htan := ((Real.hasDerivAt_tan hc.ne').comp s
    ((contDiff_rayAngle.differentiable (by simp)) s).hasDerivAt).comp_of_eq u hI hsu.symm
  have h : HasDerivAt graphFun (SignType.sign u * T +
      |u| * (1 / Real.cos (rayAngle s) ^ 2 * A * ((deriv rayLog s)⁻¹ * u⁻¹))) u := by
    have := (hasDerivAt_abs hu).mul htan
    simp only [comp_apply, hsu] at this
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun v => by
      simp [graphFun, Real.log_abs])
  rw [h.deriv]
  have hcos : 1 / Real.cos (rayAngle s) ^ 2 = 1 + T ^ 2 := by
    rw [hT, ← Real.inv_one_add_tan_sq hc.ne', one_div, inv_inv]
  obtain ⟨hT0, hT1⟩ := tan_rayAngle_mem s
  have hA' := abs_deriv_rayAngle_lt s
  rw [← hA] at hA'
  have hL := deriv_rayLog_pos s
  have h3 : √3 * T ≤ 1 := by rw [mul_comm, ← le_div_iff₀ (by positivity)]; exact hT1
  have hq : 0 < √3 := by positivity
  have hsign : |(SignType.sign u : ℝ) * T| = T := by
    rcases hu.lt_or_gt with h | h <;> simp [h] <;> exact hT0
  have hbound : T + (1 + T ^ 2) * |A| / (deriv rayLog s) < √3 := by
    have hsq : (1.731 : ℝ) < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have hπ := Real.pi_lt_d2
    rw [← lt_sub_iff_add_lt', div_lt_iff₀ hL, hd]
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self A) (mul_nonneg hq.le hT0),
      mul_le_mul_of_nonneg_left (le_abs_self A) hT0, mul_nonneg (mul_nonneg hT0 hT0) (abs_nonneg A),
      mul_le_mul_of_nonneg_right h3 (abs_nonneg A)]
  refine lt_of_le_of_lt ((abs_add_le _ _).trans (le_of_eq ?_)) hbound
  rw [hsign, hcos, abs_mul, abs_mul, abs_mul, abs_mul, abs_inv, abs_inv, abs_abs,
    abs_of_pos hL, abs_of_pos (show 0 < 1 + T ^ 2 by positivity)]
  have := (abs_pos.2 hu).ne'
  field_simp

/-- In the plane of the sector `[4π/3, 2π]` the two upright coordinates. -/
theorem upright_two (w : EuclideanSpace ℝ (Fin 2)) :
    upright 2 w 0 = -(√3 / 2) * w 0 - 1 / 2 * w 1 ∧
      upright 2 w 1 = 1 / 2 * w 0 - √3 / 2 * w 1 := by
  obtain ⟨θ, -, e⟩ := exists_eq_polar w 0
  obtain ⟨h1, h2⟩ : Real.cos (θ + uprightAngle 2) = -(√3 / 2) * cos θ - 1 / 2 * sin θ ∧
      Real.sin (θ + uprightAngle 2) = 1 / 2 * cos θ - √3 / 2 * sin θ := by
    rw [show uprightAngle 2 = -(π / 6) - π by simp [uprightAngle]; ring, ← add_sub_assoc,
      Real.cos_sub_pi, Real.sin_sub_pi, Real.cos_add, Real.sin_add, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    constructor <;> ring
  rw [e, upright_polar]
  simp only [Trisection.polar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    h1, h2]
  constructor <;> ring

/-- **The region over the function, turned back, is the region under a graph.**  The graph
passes through the origin and there crosses from negative to positive abscissa as the upright
abscissa falls. -/
theorem exists_tiltedGraph {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : ℝ → ℝ, ContDiff ℝ ∞ τ ∧
      (∀ w : EuclideanSpace ℝ (Fin 2),
        (ε * graphFun (upright 2 w 0 / ε) ≤ upright 2 w 1 ↔ w 1 ≤ τ (w 0)) ∧
        (ε * graphFun (upright 2 w 0 / ε) = upright 2 w 1 ↔ w 1 = τ (w 0))) ∧
      (∃ R, ∀ g, R ≤ |g| → τ g = min 0 (√3 * g)) ∧
      (∀ w : EuclideanSpace ℝ (Fin 2), w 1 = τ (w 0) →
        (0 < upright 2 w 0 ↔ w 0 < 0)) ∧ τ 0 = 0 := by
  set F : ℝ × ℝ → ℝ := fun p => √3 / 2 * p.2 - 1 / 2 * p.1 +
    ε * graphFun ((-(√3 / 2) * p.1 - 1 / 2 * p.2) / ε) with hF
  have hq : 0 < √3 := by positivity
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hFs : ContDiff ℝ ∞ F := ((contDiff_const.mul contDiff_snd).sub
    (contDiff_const.mul contDiff_fst)).add (contDiff_const.mul (contDiff_graphFun.comp
      (((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd)).div_const _)))
  have hFd : ∀ g t, HasDerivAt (fun t => F (g, t))
      (√3 / 2 - 1 / 2 * deriv graphFun ((-(√3 / 2) * g - 1 / 2 * t) / ε)) t := fun g t => by
    have h1 : HasDerivAt (fun t => (-(√3 / 2) * g - 1 / 2 * t) / ε) (-(1 / 2) / ε) t := by
      simpa using (((hasDerivAt_id t).const_mul (1 / 2 : ℝ)).const_sub (-(√3 / 2) * g)).div_const ε
    have h2 := (((contDiff_graphFun.differentiable (by simp)) _).hasDerivAt.comp t h1).const_mul ε
    have h3 := (((hasDerivAt_id t).const_mul (√3 / 2)).sub_const (1 / 2 * g)).add h2
    refine h3.congr_deriv ?_
    field_simp
    ring
  have hpos : ∀ g t, 0 < deriv (fun t => F (g, t)) t := fun g t => by
    rw [(hFd g t).deriv]
    have := abs_lt.1 (abs_deriv_graphFun_lt ((-(√3 / 2) * g - 1 / 2 * t) / ε))
    linarith
  have hbij : ∀ g, Bijective fun t => F (g, t) := fun g => by
    have hm := strictMono_of_deriv_pos (hpos g)
    have hφ : ∀ t, 0 ≤ ε * graphFun ((-(√3 / 2) * g - 1 / 2 * t) / ε) ∧
        √3 * (ε * graphFun ((-(√3 / 2) * g - 1 / 2 * t) / ε)) ≤
          |-(√3 / 2) * g - 1 / 2 * t| := fun t => by
      refine ⟨mul_nonneg hε.le (graphFun_nonneg _), ?_⟩
      have := mul_le_mul_of_nonneg_left (sqrt_three_mul_graphFun_le
        ((-(√3 / 2) * g - 1 / 2 * t) / ε)) hε.le
      rw [abs_div, abs_of_pos hε, mul_div_cancel₀ _ hε.ne'] at this
      linarith
    have hψ : ∀ t φ : ℝ, √3 * φ ≤ |-(√3 / 2) * g - 1 / 2 * t| →
        √3 * φ ≤ √3 / 2 * |g| + 1 / 2 * |t| := fun t φ h => by
      refine h.trans ((abs_sub _ _).trans (le_of_eq ?_))
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (half_pos hq), abs_of_pos (one_half_pos (α := ℝ))]
    refine ⟨hm.injective, fun y => ?_⟩
    refine intermediate_value_univ (-(10 * (|y| + |g|))) (10 * (|y| + |g|))
      (hFs.continuous.comp (by fun_prop)) ⟨?_, ?_⟩
    · simp only [hF]
      obtain ⟨h1, h2⟩ := hφ (-(10 * (|y| + |g|)))
      have hle2 := hψ (-(10 * (|y| + |g|))) _ h2
      simp only [comp_apply]
      nlinarith [abs_nonneg y, abs_nonneg g, abs_neg (10 * (|y| + |g|)),
        abs_of_nonneg (show (0 : ℝ) ≤ 10 * (|y| + |g|) by positivity),
        le_abs_self y, neg_abs_le y, mul_le_mul_of_nonneg_left (neg_abs_le y) hq.le,
        mul_le_mul_of_nonneg_left (neg_abs_le g) hq.le,
        mul_nonneg hq.le (abs_nonneg g), mul_nonneg hq.le (abs_nonneg y)]
    · simp only [hF]
      obtain ⟨h1, h2⟩ := hφ (10 * (|y| + |g|))
      simp only [comp_apply]
      nlinarith [abs_nonneg y, abs_nonneg g, le_abs_self y, le_abs_self g,
        mul_le_mul_of_nonneg_left (le_abs_self y) hq.le,
        mul_le_mul_of_nonneg_left (le_abs_self g) hq.le,
        mul_nonneg hq.le (abs_nonneg g), mul_nonneg hq.le (abs_nonneg y)]
  set I : ℝ × ℝ → ℝ := fun p => (Equiv.ofBijective _ (hbij p.1)).symm p.2
  have hI : ∀ g y, F (g, I (g, y)) = y := fun g y =>
    (Equiv.ofBijective _ (hbij g)).apply_symm_apply y
  have hI' : ∀ g t, I (g, F (g, t)) = t := fun g t =>
    (Equiv.ofBijective _ (hbij g)).symm_apply_apply t
  have hIs : ContDiff ℝ ∞ I := contDiff_fibrewiseInverse hFs hpos hI hI'
  have hle : ∀ g t, F (g, t) ≤ 0 ↔ t ≤ I (g, 0) := fun g t => by
    conv_lhs => rw [← hI g 0]
    exact (strictMono_of_deriv_pos (hpos g)).le_iff_le
  have heq : ∀ g t, F (g, t) = 0 ↔ t = I (g, 0) := fun g t =>
    ⟨fun h => by rw [← h, hI'], fun h => h ▸ hI g 0⟩
  refine ⟨fun g => I (g, 0), hIs.comp (contDiff_id.prodMk contDiff_const), fun w => ?_, ?_,
    fun w hw => ?_, ?_⟩
  · rw [← hle, ← heq, (upright_two w).1, (upright_two w).2]
    simp only [hF]
    constructor <;> constructor <;> intro h <;> linarith
  · obtain ⟨R, hR, hfar⟩ := exists_graphFun_eq
    refine ⟨2 * ε * R, fun g hg => ?_⟩
    suffices h : F (g, min 0 (√3 * g)) = 0 by
      conv_rhs => rw [← hI' g (min 0 (√3 * g)), h]
    have h3 : ∀ x : ℝ, ε * (x / ε / √3) = x * √3 / 3 := fun x => by
      field_simp
      linear_combination -x * hsq
    simp only [hF]
    rcases abs_cases g with ⟨e, hg0⟩ | ⟨e, hg0⟩ <;> rw [e] at hg
    · rw [min_eq_left (mul_nonneg hq.le hg0)]
      have hu : |(-(√3 / 2) * g - 1 / 2 * 0) / ε| = √3 / 2 * g / ε := by
        rw [show (-(√3 / 2) * g - 1 / 2 * 0) / ε = -(√3 / 2 * g / ε) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      rw [hfar _ ?_, hu, h3]
      · linear_combination g / 6 * hsq
      rw [hu, le_div_iff₀ hε]
      nlinarith
    · rw [min_eq_right (mul_nonpos_of_nonneg_of_nonpos hq.le hg0.le)]
      have hu : |(-(√3 / 2) * g - 1 / 2 * (√3 * g)) / ε| = -(√3 * g) / ε := by
        rw [show (-(√3 / 2) * g - 1 / 2 * (√3 * g)) / ε = -(√3 * g) / ε by ring,
          abs_of_nonneg (div_nonneg (by nlinarith) hε.le)]
      rw [hfar _ ?_, hu, h3]
      · linear_combination g / 6 * hsq
      rw [hu, le_div_iff₀ hε]
      nlinarith
  · set u := upright 2 w 0 / ε
    have h0 : F (w 0, w 1) = 0 := by rw [hw]; exact hI _ 0
    simp only [hF] at h0
    obtain ⟨e0, -⟩ := upright_two w
    have hu : ε * u = upright 2 w 0 := mul_div_cancel₀ _ hε.ne'
    rw [← e0] at h0
    have h1 := mul_nonneg hε.le (graphFun_nonneg u)
    have h2 := mul_le_mul_of_nonneg_left (sqrt_three_mul_graphFun_le u) hε.le
    have h3 : ε * |u| = |upright 2 w 0| := by rw [← hu, abs_mul, abs_of_pos hε]
    rw [h3] at h2
    change √3 / 2 * w 1 - 1 / 2 * w 0 + ε * graphFun u = 0 at h0
    constructor
    · intro hpu
      rw [abs_of_pos hpu] at h2
      nlinarith
    · intro hw0
      by_contra hn
      push Not at hn
      rw [abs_of_nonpos hn] at h2
      nlinarith
  · show I (0, 0) = 0
    conv_rhs => rw [← hI' 0 0]
    simp [hF, graphFun_zero]

end HandleCalculus

end
