/-
Loops that rotate no faster than the equation of an elliptic deformation wind below one class.
-/
import Canon.Lemmas.FloerApplications.Taubes.EllipticDeformation
import Canon.Lemmas.FloerApplications.Taubes.Independence.Notions
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rotation below a class

A solution `η` of `η' = i S η` turns with the speed `⟪S η, η⟫ / |η|²`.  Along an elliptic
deformation no vector is turned over one period by a multiple of `2π`, as the monodromy has
determinant one and `det (Φ - 1) > 0`.  At the scalar end `q` every vector turns by `mean q`, so
along the whole deformation all turn by less than `2π (k + 1)` with `k = ⌊mean q / 2π⌋`, and a
loop that turns no faster, up to an error of small integral, winds less than that.

## Main result

* `GaugeAnalysis.rotatesBelow_of_isEllipticDeformation`.
-/

open scoped Topology RealInnerProductSpace
open Set Filter MeasureTheory FarFloer.Taubes

noncomputable section

namespace GaugeAnalysis

/-- The turning speed of a vector under a symmetric potential. -/
def turningSpeed (L : ℂ →L[ℝ] ℂ) (a : ℂ) : ℝ := ⟪L a, a⟫ / ‖a‖ ^ 2

/-- The turning speed does not depend on a positive factor. -/
theorem turningSpeed_smul (L : ℂ →L[ℝ] ℂ) {c : ℝ} (hc : c ≠ 0) (a : ℂ) :
    turningSpeed L (c • a) = turningSpeed L a := by
  rw [turningSpeed, turningSpeed, map_smul, real_inner_smul_left, real_inner_smul_right, norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc, ← sq,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- The turning speed is the imaginary part of the logarithmic speed. -/
theorem im_mul_apply_div (L : ℂ →L[ℝ] ℂ) (a : ℂ) :
    (Complex.I * L a / a).im = turningSpeed L a := by
  rw [mul_div_assoc, Complex.I_mul_im, turningSpeed, Complex.inner, Complex.div_re,
    ← Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- The turning speed is Lipschitz in the angle. -/
theorem turningSpeed_sub_le (L : ℂ →L[ℝ] ℂ) {K : ℝ} (hK : ‖L‖ ≤ K) {z : ℂ} (hz : ‖z‖ = 1)
    (a b : ℝ) :
    turningSpeed L (z * Complex.exp (a * Complex.I)) - turningSpeed L (z * Complex.exp (b * Complex.I))
      ≤ 2 * K * |a - b| := by
  set v := z * Complex.exp (a * Complex.I)
  set w := z * Complex.exp (b * Complex.I)
  have hv : ‖v‖ = 1 := by simp [v, hz, Complex.norm_exp_ofReal_mul_I]
  have hw : ‖w‖ = 1 := by simp [w, hz, Complex.norm_exp_ofReal_mul_I]
  have hvw : ‖v - w‖ ≤ |a - b| := by
    have e : v - w = w * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
      simp only [v, w, mul_sub, mul_one, mul_assoc, ← Complex.exp_add]
      congr 3
      push_cast
      ring
    rw [e, norm_mul, hw, one_mul, ← Real.norm_eq_abs]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hL : ∀ x, ‖L x‖ ≤ K * ‖x‖ := fun x =>
    (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg x))
  rw [turningSpeed, turningSpeed, hv, hw, one_pow, div_one, div_one,
    show ⟪L v, v⟫ - ⟪L w, w⟫ = ⟪L (v - w), v⟫ + ⟪L w, v - w⟫ by
      rw [map_sub, inner_sub_left, inner_sub_right]; ring]
  refine (add_le_add ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)))
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hL _) (norm_nonneg _)))).trans ?_
  rw [hv, hw]
  nlinarith

/-- A path without zeros is the exponential of the integral of its logarithmic derivative. -/
theorem eq_mul_exp_integral {η η' : ℝ → ℂ} (hη : ∀ t, HasDerivAt η (η' t) t) (hη' : Continuous η')
    (hne : ∀ t, η t ≠ 0) (t : ℝ) :
    η t = η 0 * Complex.exp (∫ x in (0 : ℝ)..t, η' x / η x) := by
  have hc : Continuous fun x => η' x / η x :=
    hη'.div (continuous_iff_continuousAt.2 fun x => (hη x).continuousAt) hne
  have hd : ∀ x, HasDerivAt (fun x => η x * Complex.exp (-∫ y in (0 : ℝ)..x, η' y / η y)) 0 x :=
    fun x => ((hη x).fun_mul
      (hc.integral_hasStrictDerivAt 0 x).hasDerivAt.fun_neg.cexp).congr_deriv (by
        field_simp [hne x]
        ring)
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  simp only [intervalIntegral.integral_same, neg_zero, Complex.exp_zero, mul_one] at h
  rw [← h, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- A path without zeros points along the angle that is the integral of its turning. -/
theorem eq_smul_unit {η η' : ℝ → ℂ} (hη : ∀ t, HasDerivAt η (η' t) t) (hη' : Continuous η')
    (hne : ∀ t, η t ≠ 0) (t : ℝ) :
    ∃ c : ℝ, 0 < c ∧ η t = c •
      ((η 0 / ‖η 0‖) * Complex.exp ((∫ x in (0 : ℝ)..t, (η' x / η x).im : ℝ) * Complex.I)) := by
  have hi : IntervalIntegrable (fun x => η' x / η x) volume 0 t :=
    (hη'.div (continuous_iff_continuousAt.2 fun x => (hη x).continuousAt) hne).intervalIntegrable _ _
  refine ⟨‖η 0‖ * Real.exp (∫ x in (0 : ℝ)..t, η' x / η x).re,
    mul_pos (norm_pos_iff.2 (hne 0)) (Real.exp_pos _), ?_⟩
  rw [show (∫ x in (0 : ℝ)..t, (η' x / η x).im) = (∫ x in (0 : ℝ)..t, η' x / η x).im from
    Complex.imCLM.intervalIntegral_comp_comm hi]
  conv_lhs => rw [eq_mul_exp_integral hη hη' hne t, ← Complex.re_add_im (∫ x in (0 : ℝ)..t, η' x / η x),
    Complex.exp_add]
  have h0 : (‖η 0‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne 0))
  rw [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_exp]
  field_simp

/-- The determinant of the monodromy of a symmetric potential is one. -/
theorem planeDet_eq_one {S G : ℝ → ℂ →L[ℝ] ℂ} (hS : ∀ t v w, ⟪S t v, w⟫ = ⟪v, S t w⟫)
    (hG0 : G 0 = 1) (hG : ∀ t, HasDerivAt G (potentialEquation (S t) * G t) t) (t : ℝ) :
    planeDet (G t) = 1 := by
  have hd : ∀ x, HasDerivAt (fun x => planeDet (G x)) 0 x := fun x => by
    have h1 := hasDerivAt_apply hG 1 x
    have hI := hasDerivAt_apply hG Complex.I x
    refine (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1).fun_mul
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hI)).fun_sub
      ((Complex.imCLM.hasFDerivAt.comp_hasDerivAt x h1).fun_mul
        (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hI))).congr_deriv ?_
    have hs := hS x (G x 1) (G x Complex.I)
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im] at hs
    simp only [potentialEquation_apply, Complex.reCLM_apply, Complex.imCLM_apply,
      Function.comp_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    linarith
  have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t 0
  rw [this, hG0]
  simp [planeDet]

/-- A map of determinant one with `det (L - 1) > 0` has no positive eigenvalue. -/
theorem apply_ne_smul {L : ℂ →L[ℝ] ℂ} (h1 : planeDet L = 1) (hpos : 0 < planeDet (L - 1)) {z : ℂ}
    (hz : z ≠ 0) {c : ℝ} (hc : 0 < c) : L z ≠ c • z := fun h => by
  have e : planeDet (L - 1) = 2 - ((L 1).re + (L Complex.I).im) := by
    rw [planeDet] at h1
    simp only [planeDet, sub_apply, one_apply_eq_self, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, sub_zero]
    linarith
  rw [apply_eq_re_im] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hre him
  set tr := (L 1).re + (L Complex.I).im with htr
  have key : c ^ 2 - tr * c + 1 = 0 := by
    rw [planeDet] at h1
    rcases (not_and_or.1 fun h0 : z.re = 0 ∧ z.im = 0 => hz (Complex.ext h0.1 h0.2)) with h0 | h0 <;>
      refine (mul_eq_zero.1 ?_).resolve_left h0 <;> rw [htr]
    · linear_combination ((L Complex.I).im - c) * hre - (L Complex.I).re * him - z.re * h1
    · linear_combination ((L 1).re - c) * him - (L 1).im * hre - z.im * h1
  rw [e] at hpos
  nlinarith [sq_nonneg (c - 1)]

/-- The vectors of an injective monodromy stay non-zero. -/
theorem apply_ne_zero {L : ℂ →L[ℝ] ℂ} (h1 : planeDet L = 1) {z : ℂ} (hz : z ≠ 0) : L z ≠ 0 :=
  fun h => by
  rw [apply_eq_re_im] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.zero_re, Complex.zero_im] at hre him
  rw [planeDet] at h1
  refine hz (Complex.ext ?_ ?_)
  · simp only [Complex.zero_re]
    linear_combination (L Complex.I).im * hre - (L Complex.I).re * him - z.re * h1
  · simp only [Complex.zero_im]
    linear_combination (L 1).re * him - (L 1).im * hre - z.im * h1

/-- The monodromy depends continuously on the parameter and the time. -/
theorem continuousOn_monodromy {ω G : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hω : Continuous fun q : ℝ × ℝ => ω q.1 q.2) (hG0 : ∀ r, G r 0 = 1)
    (hG : ∀ r t, HasDerivAt (G r) (ω r t * G r t) t) :
    ContinuousOn (fun q : ℝ × ℝ => G q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) hω.continuousOn
  rintro ⟨r₀, t₀⟩ ⟨hr₀, ht₀⟩
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (continuous_iff_continuousAt.2 fun t => (hG r₀ t).continuousAt).continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK (r₀, 0) ⟨hr₀, le_rfl, zero_le_one⟩)
  have hlim : Tendsto (fun ε : ℝ => gronwallBound 0 K ε 1) (𝓝 0) (𝓝 0) := by
    have := (gronwallBound_continuous_ε 0 K (1 : ℝ)).tendsto 0
    simpa [gronwallBound_ε0] using this
  obtain ⟨e, he, heb⟩ := Metric.tendsto_nhds_nhds.1 hlim (η / 2) (half_pos hη)
  have hu : ∀ᶠ r in 𝓝 r₀, ∀ t ∈ Icc (0 : ℝ) 1, ‖ω r t - ω r₀ t‖ < e / 2 / (B + 1) := by
    obtain ⟨v, hv, hv'⟩ := isCompact_Icc.mem_uniformity_of_prod (k := Icc (0 : ℝ) 1) (s := univ)
      (f := ω) (u := {p | dist p.1 p.2 < e / 2 / (B + 1)}) hω.continuousOn (mem_univ r₀)
      (Metric.dist_mem_uniformity (by positivity))
    refine Filter.mem_of_superset (nhdsWithin_univ r₀ ▸ hv) fun r hr t ht => ?_
    rw [← dist_eq_norm]
    exact hv' r hr t ht
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hu
  obtain ⟨δ₂, hδ₂, hδ₂'⟩ := Metric.continuousAt_iff.1 (hG r₀ t₀).continuousAt (η / 2) (half_pos hη)
  refine ⟨min δ δ₂, lt_min hδ hδ₂, fun {q} hq hd => ?_⟩
  obtain ⟨r, t⟩ := q
  obtain ⟨hr, ht⟩ := hq
  rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff] at hd
  have hb : ‖G r t - G r₀ t‖ ≤ gronwallBound 0 K (e / 2) (t - 0) :=
    norm_le_gronwallBound_of_norm_deriv_right_le (f := fun t => G r t - G r₀ t)
      (f' := fun t => ω r t * (G r t - G r₀ t) + (ω r t - ω r₀ t) * G r₀ t) (δ := 0) (K := K)
      (ε := e / 2) (a := 0) (b := 1)
      (fun x _ => ((hG r x).continuousAt.sub (hG r₀ x).continuousAt).continuousWithinAt)
      (fun x _ => (((hG r x).fun_sub (hG r₀ x)).congr_deriv
        (by rw [mul_sub, sub_mul]; abel)).hasDerivWithinAt)
      (by simp [hG0]) (fun x hx => by
        refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (hK (r, x) ⟨hr, hx.1, hx.2.le⟩) (norm_nonneg _)))
          ((norm_mul_le _ _).trans ?_))
        calc ‖ω r x - ω r₀ x‖ * ‖G r₀ x‖ ≤ e / 2 / (B + 1) * (B + 1) :=
              mul_le_mul (hδ' hd.1.1 x ⟨hx.1, hx.2.le⟩).le
                ((hB x ⟨hx.1, hx.2.le⟩).trans (by linarith)) (norm_nonneg _) (by positivity)
          _ = e / 2 := by field_simp) t ht
  have h1 : gronwallBound 0 K (e / 2) (t - 0) ≤ gronwallBound 0 K (e / 2) 1 :=
    gronwallBound_mono le_rfl (half_pos he).le hK0 (by linarith [ht.2])
  have h2 : gronwallBound 0 K (e / 2) 1 < η / 2 := by
    have := heb (show dist (e / 2) 0 < e by
      rw [dist_zero_right, Real.norm_of_nonneg (half_pos he).le]; linarith)
    rw [dist_zero_right, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans_lt this
  calc dist (G r t) (G r₀ t₀) ≤ dist (G r t) (G r₀ t) + dist (G r₀ t) (G r₀ t₀) :=
        dist_triangle _ _ _
    _ < η / 2 + η / 2 := add_lt_add (by rw [dist_eq_norm]; linarith) (hδ₂' hd.2.2)
    _ = η := add_halves η

/-- The turning over one period of the vectors of a continuous monodromy is continuous. -/
theorem continuousOn_turningAngle {P G : ℝ → ℝ → ℂ →L[ℝ] ℂ}
    (hP : Continuous fun x : ℝ × ℝ => P x.1 x.2)
    (hG : ContinuousOn (fun x : ℝ × ℝ => G x.1 x.2) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    (hne : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → ∀ t, G r t z ≠ 0) :
    ContinuousOn (fun x : ℝ × ℂ => ∫ t in (0 : ℝ)..1, turningSpeed (P x.1 t) (G x.1 t x.2))
      (Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1) := by
  set dom := Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1
  have hF : ContinuousOn (fun y : (ℝ × ℂ) × ℝ => turningSpeed (P y.1.1 y.2) (G y.1.1 y.2 y.1.2))
      (dom ×ˢ Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun y : (ℝ × ℂ) × ℝ => G y.1.1 y.2 y.1.2) (dom ×ˢ Icc (0 : ℝ) 1) :=
      (hG.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun y hy => ⟨hy.1.1, hy.2⟩).clm_apply (continuous_snd.comp continuous_fst).continuousOn
    have h2 : ContinuousOn (fun y : (ℝ × ℂ) × ℝ => P y.1.1 y.2) (dom ×ˢ Icc (0 : ℝ) 1) :=
      (hP.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).continuousOn
    exact ((h2.clm_apply h1).inner h1).div (h1.norm.pow 2) fun y hy =>
      pow_ne_zero 2 (norm_ne_zero_iff.2 (hne _ hy.1.1 _ (by simpa using hy.1.2) _))
  obtain ⟨C, hC⟩ := ((isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)).prod
    isCompact_Icc).exists_bound_of_continuousOn hF
  intro x hx
  refine intervalIntegral.continuousWithinAt_of_dominated_interval
    (F := fun (y : ℝ × ℂ) (t : ℝ) => turningSpeed (P y.1 t) (G y.1 t y.2))
    (bound := fun _ => C) ?_ ?_ intervalIntegrable_const ?_
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_uIoc
    refine hF.comp (f := fun t : ℝ => (y, t)) (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨hy, ?_⟩
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  · filter_upwards [self_mem_nhdsWithin] with y hy
    refine Eventually.of_forall fun t ht => hC (y, t) ⟨hy, ?_⟩
    rw [uIoc_of_le zero_le_one] at ht
    exact Ioc_subset_Icc_self ht
  · refine Eventually.of_forall fun t ht => ?_
    rw [uIoc_of_le zero_le_one] at ht
    exact (hF.comp (f := fun y : ℝ × ℂ => (y, t))
      (continuous_id.prodMk continuous_const).continuousOn
      fun y hy => ⟨hy, Ioc_subset_Icc_self ht⟩) x hx

/-- If the speeds of two angles differ by no more than a multiple of their distance and a
non-negative error, the angles differ by at most a multiple of the integral of the error. -/
theorem sub_le_of_slope_le {Θ Φ θ φ δ : ℝ → ℝ} {K κ : ℝ} (hK : 0 ≤ K)
    (hΘ : ∀ t, HasDerivAt Θ (θ t) t) (hΦ : ∀ t, HasDerivAt Φ (φ t) t) (h0 : Θ 0 = Φ 0)
    (hδ : Continuous δ) (hδ0 : ∀ t, 0 ≤ δ t) (hint : (∫ t in (0 : ℝ)..1, δ t) ≤ κ)
    (hslope : ∀ t ∈ Icc (0 : ℝ) 1, θ t - φ t ≤ 2 * K * |Θ t - Φ t| + δ t) :
    Θ 1 - Φ 1 ≤ Real.exp (2 * K) * κ := by
  have hw : ∀ t, HasDerivAt (fun t => (Θ t - Φ t) * Real.exp (-(2 * K) * t) -
      ∫ x in (0 : ℝ)..t, δ x)
      ((θ t - φ t - 2 * K * (Θ t - Φ t)) *
        Real.exp (-(2 * K) * t) - δ t) t := fun t =>
    ((((hΘ t).fun_sub (hΦ t)).fun_mul ((hasDerivAt_id t).const_mul (-(2 * K))).exp).fun_sub
      (hδ.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv (by simp only [id, mul_one]; ring)
  set u : ℝ → ℝ := fun t => (Θ t - Φ t) * Real.exp (-(2 * K) * t) - ∫ x in (0 : ℝ)..t, δ x
  have hu : u 1 ≤ 0 := by
    by_contra! hu1
    have hu0 : u 0 ≤ 0 := by simp [u, h0]
    obtain ⟨a, ha⟩ := (isCompact_Icc.inter_right (isClosed_le
      (continuous_iff_continuousAt.2 fun t => (hw t).continuousAt) continuous_const)).exists_isGreatest
      (s := Icc (0 : ℝ) 1 ∩ {t | u t ≤ 0}) ⟨0, left_mem_Icc.2 zero_le_one, hu0⟩
    have hgt : ∀ t, a < t → t ≤ 1 → 0 < u t := fun t h1 h2 => not_le.1 fun h0 =>
      h1.not_ge (ha.2 ⟨⟨ha.1.1.1.trans h1.le, h2⟩, h0⟩)
    have hanti : AntitoneOn u (Icc a 1) := antitoneOn_of_deriv_nonpos (convex_Icc a 1)
      (fun t _ => (hw t).continuousAt.continuousWithinAt)
      (fun t _ => (hw t).differentiableAt.differentiableWithinAt) fun t ht => by
        rw [interior_Icc] at ht
        rw [(hw t).deriv]
        have h0 : 0 ≤ t := ha.1.1.1.trans ht.1.le
        have hpos' := hgt t ht.1 ht.2.le
        have hΔ : 0 ≤ Θ t - Φ t := by
          have hi : 0 ≤ ∫ x in (0 : ℝ)..t, δ x :=
            intervalIntegral.integral_nonneg h0 fun x _ => hδ0 x
          exact (pos_of_mul_pos_left (show 0 < (Θ t - Φ t) * Real.exp (-(2 * K) * t) by
            simp only [u] at hpos'; linarith) (Real.exp_pos _).le).le
        have hs := hslope t ⟨h0, ht.2.le⟩
        rw [abs_of_nonneg hΔ] at hs
        have hexp : Real.exp (-(2 * K) * t) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
        have h4 := mul_le_mul_of_nonneg_right (show θ t -
          φ t - 2 * K * (Θ t - Φ t) ≤ δ t by linarith)
          (Real.exp_pos (-(2 * K) * t)).le
        linarith [mul_le_mul_of_nonneg_left hexp (hδ0 t)]
    have := hanti (left_mem_Icc.2 ha.1.1.2) (right_mem_Icc.2 ha.1.1.2) ha.1.1.2
    exact not_le.2 hu1 (this.trans ha.1.2)
  simp only [u, mul_one] at hu
  have h5 : (Θ 1 - Φ 1) * Real.exp (-(2 * K)) ≤ κ := by linarith
  have := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (2 * K)).le
  rwa [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at this

/-- Every potential of an elliptic deformation rotates below the class of its scalar end. -/
theorem rotatesBelow_of_isEllipticDeformation {P : ℝ → ℝ → ℂ →L[ℝ] ℂ} {S : ℝ → ℂ →L[ℝ] ℂ}
    {q : ℝ → ℝ} (h : IsEllipticDeformation P S)
    (hq : ∀ t, P 1 t = (q t : ℂ) • ContinuousLinearMap.id ℝ ℂ) :
    (∀ n : ℤ, mean q ≠ 2 * Real.pi * n) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, RotatesBelow (P r) ⌊mean q / (2 * Real.pi)⌋ := by
  obtain ⟨-, hP, hr, hI⟩ := h
  have hω : Continuous fun x : ℝ × ℝ => potentialEquation (P x.1 x.2) :=
    continuous_potentialEquation.comp hP
  choose G hG0 hG using fun r => LinearEquationLine.exists_solution
    (ω := fun t => potentialEquation (P r t)) (hω.comp (continuous_const.prodMk continuous_id))
  have hsymm : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t v w, ⟪P r t v, w⟫ = ⟪v, P r t w⟫ :=
    fun r hr' => (hr r hr').2.2.1
  have hdet : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t, planeDet (G r t) = 1 := fun r hr' =>
    planeDet_eq_one (hsymm r hr') (hG0 r) (hG r)
  have hpos : ∀ r ∈ Icc (0 : ℝ) 1, 0 < planeDet (G r 1 - 1) := fun r hr' => by
    have hc : Continuous fun x : ℝ × ℝ => P (r + x.1 * (1 - r)) x.2 :=
      hP.comp (f := fun x : ℝ × ℝ => (r + x.1 * (1 - r), x.2)) (by fun_prop)
    refine IsEllipticDeformation.planeDet_pos (P := fun x => P (r + x * (1 - r))) (S := P r)
      ⟨by simp, hc, fun x hx => hr _ ⟨by nlinarith [hr'.1, hr'.2, hx.1],
          by nlinarith [hr'.1, hr'.2, hx.2]⟩, by simpa using hI⟩ (hG0 r) (hG r)
  have hnz : ∀ r ∈ Icc (0 : ℝ) 1, ∀ z : ℂ, ‖z‖ = 1 → ∀ t, G r t z ≠ 0 := fun r hr' z hz t =>
    apply_ne_zero (hdet r hr' t) (norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero))
  let ang : ℝ × ℂ → ℝ := fun x => ∫ t in (0 : ℝ)..1, turningSpeed (P x.1 t) (G x.1 t x.2)
  let dom : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ Metric.sphere (0 : ℂ) 1
  have hdom : ∀ x ∈ dom, x.1 ∈ Icc (0 : ℝ) 1 ∧ ‖x.2‖ = 1 := fun x hx => ⟨hx.1, by simpa using hx.2⟩
  have hang : ∀ x ∈ dom, ∀ n : ℤ, ang x ≠ 2 * Real.pi * n := by
    rintro ⟨r, z⟩ hx n hn
    obtain ⟨hr', hz⟩ := hdom _ hx
    have hd := hasDerivAt_apply (hG r) z
    have hc : Continuous fun t => potentialEquation (P r t) (G r t z) :=
      (hω.comp (continuous_const.prodMk continuous_id)).clm_apply
        (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt)
    obtain ⟨c, hc0, hc'⟩ := eq_smul_unit hd hc (hnz r hr' z hz) 1
    simp only [potentialEquation_apply, im_mul_apply_div, hG0, one_apply_eq_self, hz,
      Complex.ofReal_one, div_one] at hc'
    change ang (r, z) = _ at hn
    simp only [ang] at hn
    rw [hn, show ((2 * Real.pi * n : ℝ) : ℂ) * Complex.I = n * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I, mul_one] at hc'
    exact apply_ne_smul (hdet r hr' 1) (hpos r hr') (norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero))
      hc0 hc'
  have hone : ∀ z : ℂ, ‖z‖ = 1 → ang (1, z) = mean q := fun z hz =>
    intervalIntegral.integral_congr fun t _ => by
      show turningSpeed (P 1 t) (G 1 t z) = q t
      have h0 := hnz 1 (right_mem_Icc.2 zero_le_one) z hz t
      simp only [turningSpeed, hq, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        ← Complex.real_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [mul_div_cancel_right₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 h0))]
  have hpt : ((1 : ℝ), (1 : ℂ)) ∈ dom := ⟨right_mem_Icc.2 zero_le_one, by simp⟩
  have hmean : ∀ n : ℤ, mean q ≠ 2 * Real.pi * n := fun n =>
    hone 1 norm_one ▸ hang _ hpt n
  refine ⟨hmean, fun r hr' => ?_⟩
  set k := ⌊mean q / (2 * Real.pi)⌋
  have hk : mean q < 2 * Real.pi * ((k : ℝ) + 1) := by
    have := Int.lt_floor_add_one (mean q / (2 * Real.pi))
    rw [div_lt_iff₀ Real.two_pi_pos] at this
    linarith
  have hcont : ContinuousOn ang dom :=
    continuousOn_turningAngle hP (continuousOn_monodromy hω hG0 hG) hnz
  have hlt : ∀ x ∈ dom, ang x < 2 * Real.pi * ((k : ℝ) + 1) := by
    intro x hx
    by_contra! hle
    have hpre : IsPreconnected dom := isPreconnected_Icc.prod
      (isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1)
    obtain ⟨y, hy, hye⟩ := hpre.intermediate_value hpt hx hcont
      (show 2 * Real.pi * ((k : ℝ) + 1) ∈ Icc (ang (1, 1)) (ang x) from
        ⟨hone 1 norm_one ▸ hk.le, hle⟩)
    exact hang y hy (k + 1) (by rw [hye]; push_cast; ring)
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)).exists_isMaxOn
    ⟨_, hpt⟩ hcont
  set gap := 2 * Real.pi * ((k : ℝ) + 1) - ang x₀ with hgapdef
  have hgap : 0 < gap := sub_pos.2 (hlt x₀ hx₀)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (hP.comp (Continuous.prodMk_right r)).continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨gap / (1 + Real.exp (2 * K)), by positivity,
    fun η δ hη _hper hne hδ hδ0 hint hle => ?_⟩
  set κ := gap / (1 + Real.exp (2 * K))
  set z := η 0 / (‖η 0‖ : ℂ) with hzdef
  have hz : ‖z‖ = 1 := by
    rw [hzdef, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne 0))]
  have hd := hasDerivAt_apply (hG r) z
  have hξc : Continuous fun t => potentialEquation (P r t) (G r t z) :=
    (hω.comp (continuous_const.prodMk continuous_id)).clm_apply
      (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt)
  have hηd : ∀ t, HasDerivAt η (deriv η t) t := fun t =>
    (hη.differentiable one_ne_zero t).hasDerivAt
  set Θ : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, (deriv η x / η x).im
  set Φ : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, turningSpeed (P r x) (G r x z)
  have hθc : Continuous fun x => (deriv η x / η x).im :=
    Complex.continuous_im.comp ((hη.continuous_deriv le_rfl).div hη.continuous hne)
  have hφc : Continuous fun x => turningSpeed (P r x) (G r x z) := by
    have e : (fun x => turningSpeed (P r x) (G r x z)) =
        fun x => (potentialEquation (P r x) (G r x z) / G r x z).im :=
      funext fun x => by rw [potentialEquation_apply, im_mul_apply_div]
    rw [e]
    exact Complex.continuous_im.comp (hξc.div
      (continuous_iff_continuousAt.2 fun t => (hd t).continuousAt) (hnz r hr' z hz))
  have hΘd : ∀ t, HasDerivAt Θ ((deriv η t / η t).im) t := fun t =>
    (hθc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hΦd : ∀ t, HasDerivAt Φ (turningSpeed (P r t) (G r t z)) t := fun t =>
    (hφc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hslope : ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv η t / η t).im - turningSpeed (P r t) (G r t z) ≤ 2 * K * |Θ t - Φ t| + δ t := by
    intro t ht
    obtain ⟨c, hc, hc'⟩ := eq_smul_unit hηd (hη.continuous_deriv le_rfl) hne t
    obtain ⟨c₂, hc₂, hc₂'⟩ := eq_smul_unit hd hξc (hnz r hr' z hz) t
    simp only [potentialEquation_apply, im_mul_apply_div, hG0, one_apply_eq_self, hz,
      Complex.ofReal_one, div_one] at hc₂'
    have h1 := hle t
    rw [show ⟪P r t (η t), η t⟫ / ‖η t‖ ^ 2 = turningSpeed (P r t) (η t) from rfl, hc',
      turningSpeed_smul _ hc.ne', ← hc'] at h1
    rw [hc₂', turningSpeed_smul _ hc₂.ne']
    have h3 := turningSpeed_sub_le (P r t) (hK t ht) hz (Θ t) (Φ t)
    simp only [Θ, Φ] at h3 ⊢
    linarith
  have hdiff : Θ 1 - Φ 1 ≤ Real.exp (2 * K) * κ :=
    sub_le_of_slope_le hK0 hΘd hΦd (by simp [Θ, Φ]) hδ hδ0 hint hslope
  have hΦ1 : Φ 1 ≤ ang x₀ := hmax (show (r, z) ∈ dom from ⟨hr', by simpa using hz⟩)
  have hkey : κ * (1 + Real.exp (2 * K)) = gap := div_mul_cancel₀ _ (by positivity)
  show Θ 1 ≤ _
  rw [hgapdef] at hkey
  linarith

end GaugeAnalysis

end
