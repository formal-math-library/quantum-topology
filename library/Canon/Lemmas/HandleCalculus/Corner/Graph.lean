/-
A smoothing of a sector whose boundary is a graph over a line.
-/
import Canon.Lemmas.HandleCalculus.Corner.Regions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A smoothing whose boundary is a graph

Let the bisector of a sector of angle `2π/3` be the vertical axis.  Turning its two rays slowly
down to the horizontal axis, as the radius falls, gives a bending of the sector onto the points
`v ≥ φ u` above a smooth function `φ` which is `|u| / √3` far away and `0` near the origin.

* `HandleCalculus.graphFamily`: the bendings, one for each of the three sectors.
* `HandleCalculus.graphFun`: the function.
* `HandleCalculus.bendPlane_graphFamily_mem_iff`: the image.
-/

open Set Function Real
open scoped ContDiff Topology

noncomputable section

namespace HandleCalculus

/-- The wedge between `f` and `π - f` is cut out by two linear conditions. -/
theorem mem_arcCone_symm_iff {f : ℝ} (h0 : 0 ≤ f) (h1 : f < π / 2)
    {w : EuclideanSpace ℝ (Fin 2)} :
    w ∈ arcCone f (π - f) ↔
      w 0 * Real.sin f ≤ w 1 * Real.cos f ∧ -(w 0 * Real.sin f) ≤ w 1 * Real.cos f := by
  have e1 : ∀ r θ : ℝ, r * Real.sin θ * Real.cos f - r * Real.cos θ * Real.sin f =
      r * Real.sin (θ - f) := fun r θ => by rw [Real.sin_sub]; ring
  have e2 : ∀ r θ : ℝ, r * Real.sin θ * Real.cos f + r * Real.cos θ * Real.sin f =
      r * Real.sin (θ + f) := fun r θ => by rw [Real.sin_add]; ring
  constructor
  · rintro ⟨r, θ, hr, h2, h3, rfl⟩
    simp only [Trisection.polar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have s1 := mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - f) (by linarith)
      (by linarith))
    have s2 := mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi (x := θ + f) (by linarith)
      (by linarith))
    constructor <;> linarith [e1 r θ, e2 r θ]
  · rintro ⟨h2, h3⟩
    obtain ⟨θ, ⟨ht, ht'⟩, e⟩ := exists_eq_polar w (f - π / 2)
    rcases (norm_nonneg w).eq_or_lt with hn | hn
    · exact ⟨0, f, le_rfl, le_rfl, by linarith, by
        rw [norm_eq_zero.1 hn.symm]; ext i; fin_cases i <;> simp [Trisection.polar]⟩
    rw [e] at h2 h3
    simp only [Trisection.polar, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h2 h3
    have s1 : 0 ≤ Real.sin (θ - f) :=
      nonneg_of_mul_nonneg_right (by linarith [e1 ‖w‖ θ]) hn
    have s2 : 0 ≤ Real.sin (θ + f) :=
      nonneg_of_mul_nonneg_right (by linarith [e2 ‖w‖ θ]) hn
    have hlo : f ≤ θ := not_lt.1 fun h =>
      s1.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith [Real.pi_pos]))
    have hhi : θ ≤ f + π := not_lt.1 fun h => by
      rw [← Real.sin_sub_two_pi] at s1
      exact s1.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))
    refine ⟨‖w‖, θ, norm_nonneg w, hlo, not_lt.1 fun h => ?_, e⟩
    rw [← Real.sin_sub_two_pi] at s2
    exact s2.not_gt (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith))

/-- The slope of the smooth step is bounded. -/
theorem exists_abs_deriv_smoothTransition_le :
    ∃ C, 0 ≤ C ∧ ∀ x, |deriv Real.smoothTransition x| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (1 : ℕ∞))).continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv Real.smoothTransition) :=
    HasCompactSupport.intro (K := Icc 0 1) isCompact_Icc fun x hx => by
      rcases not_and_or.1 hx with h | h
      · refine ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.zero_of_nonpos hy.le
      · refine ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq ?_).deriv
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with y hy
        exact Real.smoothTransition.one_of_one_le hy.le
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  exact ⟨C, (norm_nonneg _).trans (hC 0), fun x => by simpa using hC x⟩

/-- The slowness of the turning. -/
def graphSlowness : ℝ := exists_abs_deriv_smoothTransition_le.choose + 1

theorem graphSlowness_pos : 0 < graphSlowness := by
  have := exists_abs_deriv_smoothTransition_le.choose_spec.1
  unfold graphSlowness
  linarith

/-- The angle of the right ray at the logarithm `s` of the radius. -/
def rayAngle (s : ℝ) : ℝ := π / 6 * Real.smoothTransition (s / graphSlowness)

theorem rayAngle_mem (s : ℝ) : rayAngle s ∈ Icc 0 (π / 6) :=
  ⟨mul_nonneg (by positivity) (Real.smoothTransition.nonneg _),
    mul_le_of_le_one_right (by positivity) (Real.smoothTransition.le_one _)⟩

theorem cos_rayAngle_pos (s : ℝ) : 0 < Real.cos (rayAngle s) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(rayAngle_mem s).1, Real.pi_pos],
    by linarith [(rayAngle_mem s).2, Real.pi_pos]⟩

theorem rayAngle_mono : Monotone rayAngle := fun _ _ h =>
  mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right h graphSlowness_pos.le)) (by positivity)

theorem rayAngle_of_nonpos {s : ℝ} (hs : s ≤ 0) : rayAngle s = 0 := by
  rw [rayAngle, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg hs graphSlowness_pos.le), mul_zero]

theorem rayAngle_of_ge {s : ℝ} (hs : graphSlowness ≤ s) : rayAngle s = π / 6 := by
  rw [rayAngle, Real.smoothTransition.one_of_one_le ((one_le_div graphSlowness_pos).2 hs),
    mul_one]

theorem contDiff_rayAngle : ContDiff ℝ ∞ rayAngle :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.div_const _))

theorem abs_deriv_rayAngle_lt (s : ℝ) : |deriv rayAngle s| < π / 6 := by
  obtain ⟨-, hC⟩ := exists_abs_deriv_smoothTransition_le.choose_spec
  have hd : HasDerivAt rayAngle
      (π / 6 * (deriv Real.smoothTransition (s / graphSlowness) * (1 / graphSlowness))) s :=
    (((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero
      _).hasDerivAt.comp s ((hasDerivAt_id s).div_const _)).const_mul _
  rw [hd.deriv, abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < π / 6 by positivity),
    abs_of_pos (one_div_pos.2 graphSlowness_pos)]
  refine mul_lt_of_lt_one_right (by positivity) ?_
  rw [mul_one_div, div_lt_one graphSlowness_pos]
  exact (hC _).trans_lt (by unfold graphSlowness; linarith)

/-- The logarithm of the horizontal coordinate of the right ray. -/
def rayLog (s : ℝ) : ℝ := s + Real.log (Real.cos (rayAngle s))

theorem hasDerivAt_rayLog (s : ℝ) :
    HasDerivAt rayLog (1 + -Real.sin (rayAngle s) * deriv rayAngle s / Real.cos (rayAngle s)) s :=
  (hasDerivAt_id s).add
    (((contDiff_rayAngle.differentiable (by simp) s).hasDerivAt.cos).log (cos_rayAngle_pos s).ne')

theorem deriv_rayLog_pos (s : ℝ) : 0 < deriv rayLog s := by
  rw [(hasDerivAt_rayLog s).deriv]
  obtain ⟨h0, h1⟩ := rayAngle_mem s
  have hc := cos_rayAngle_pos s
  have hsc : Real.sin (rayAngle s) ≤ Real.cos (rayAngle s) := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hd := abs_deriv_rayAngle_lt s
  have hkey : |(-Real.sin (rayAngle s)) * deriv rayAngle s| < Real.cos (rayAngle s) := by
    rw [abs_mul, abs_neg, abs_of_nonneg hs]
    calc Real.sin (rayAngle s) * |deriv rayAngle s|
        ≤ Real.cos (rayAngle s) * |deriv rayAngle s| :=
          mul_le_mul_of_nonneg_right hsc (abs_nonneg _)
      _ < Real.cos (rayAngle s) :=
          mul_lt_of_lt_one_right hc (hd.trans_le (by linarith [Real.pi_le_four]))
  have : -1 < -Real.sin (rayAngle s) * deriv rayAngle s / Real.cos (rayAngle s) := by
    rw [lt_div_iff₀ hc]
    linarith [(abs_lt.1 hkey).1]
  linarith

theorem rayLog_strictMono : StrictMono rayLog := strictMono_of_deriv_pos deriv_rayLog_pos

theorem contDiff_rayLog : ContDiff ℝ ∞ rayLog :=
  contDiff_id.add (((Real.contDiff_cos.comp contDiff_rayAngle)).log fun s => (cos_rayAngle_pos s).ne')

theorem rayLog_bijective : Bijective rayLog := by
  refine ⟨rayLog_strictMono.injective, contDiff_rayLog.continuous.surjective ?_ ?_⟩
  · refine Filter.tendsto_atTop_mono' _ ?_ (Filter.tendsto_atTop_add_const_right _
      (Real.log (Real.cos (π / 6))) Filter.tendsto_id)
    filter_upwards [Filter.eventually_ge_atTop graphSlowness] with s hs
    rw [rayLog, rayAngle_of_ge hs, id]
  · refine Filter.tendsto_atBot_mono' _ ?_ Filter.tendsto_id
    filter_upwards [Filter.eventually_le_atBot 0] with s hs
    simp [rayLog, rayAngle_of_nonpos hs]

/-- The logarithm of the radius from that of the horizontal coordinate. -/
def rayLogInv (x : ℝ) : ℝ := (Equiv.ofBijective rayLog rayLog_bijective).symm x

theorem rayLog_rayLogInv (x : ℝ) : rayLog (rayLogInv x) = x :=
  (Equiv.ofBijective rayLog rayLog_bijective).apply_symm_apply x

theorem rayLogInv_rayLog (x : ℝ) : rayLogInv (rayLog x) = x :=
  (Equiv.ofBijective rayLog rayLog_bijective).symm_apply_apply x

theorem contDiff_rayLogInv : ContDiff ℝ ∞ rayLogInv := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  set s := rayLogInv x
  set e : ℝ ≃L[ℝ] ℝ :=
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv rayLog s) (deriv_rayLog_pos s).ne')
  have hd : HasFDerivAt rayLog (e : ℝ →L[ℝ] ℝ) s :=
    ((contDiff_rayLog.differentiable (by simp) s).hasDerivAt.hasFDerivAt).congr_fderiv (by
      ext; simp [e])
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h := contDiff_rayLog.contDiffAt.to_localInverse hd hne
  rw [rayLog_rayLogInv] at h
  refine h.congr_of_eventuallyEq ?_
  have hev := contDiff_rayLog.contDiffAt.image_mem_toOpenPartialHomeomorph_target hd hne
  rw [rayLog_rayLogInv] at hev
  set ε := contDiff_rayLog.contDiffAt.toOpenPartialHomeomorph rayLog hd hne
  filter_upwards [ε.open_target.mem_nhds hev] with y hy
  have hy' : rayLog (ε.symm y) = y := ε.right_inv hy
  exact (congrArg rayLogInv hy'.symm).trans (rayLogInv_rayLog _)

/-- The function whose graph bounds the smoothed sector. -/
def graphFun (u : ℝ) : ℝ := |u| * Real.tan (rayAngle (rayLogInv (Real.log |u|)))

theorem graphFun_zero : graphFun 0 = 0 := by simp [graphFun]

/-- Near zero the function vanishes. -/
theorem graphFun_of_abs_le {u : ℝ} (hu : |u| ≤ 1) : graphFun u = 0 := by
  rw [graphFun, rayAngle_of_nonpos, Real.tan_zero, mul_zero]
  have h0 : rayLog 0 = 0 := by simp [rayLog, rayAngle_of_nonpos]
  refine rayLog_strictMono.le_iff_le.1 ?_
  rw [h0, rayLog_rayLogInv]
  exact Real.log_nonpos (abs_nonneg u) hu

/-- Far away the function is `|u| / √3`. -/
theorem exists_graphFun_eq : ∃ R > 0, ∀ u, R ≤ |u| → graphFun u = |u| / √3 := by
  refine ⟨Real.exp (rayLog graphSlowness), Real.exp_pos _, fun u hu => ?_⟩
  rw [graphFun, rayAngle_of_ge, Real.tan_pi_div_six, mul_one_div]
  refine rayLog_strictMono.le_iff_le.1 ?_
  rw [rayLog_rayLogInv]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hu)).2 hu

theorem contDiff_graphFun : ContDiff ℝ ∞ graphFun := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  rcases eq_or_ne u 0 with rfl | hu
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with v hv
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hv
    exact graphFun_of_abs_le hv.le
  · have ha : ContDiffAt ℝ ∞ (fun u : ℝ => |u|) u := by
      exact (contDiffAt_norm ℝ hu).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs x).symm)
    exact ha.mul (ContDiffAt.comp (g := Real.tan)
      (f := fun u => rayAngle (rayLogInv (Real.log |u|))) u
      (Real.contDiffAt_tan.2 (cos_rayAngle_pos _).ne')
      ((contDiff_rayAngle.comp contDiff_rayLogInv).contDiffAt.comp u
        (ha.log (abs_ne_zero.2 hu))))

/-- **The turned sector is the region above the graph.** -/
theorem mem_arcCone_rayAngle_iff (w : EuclideanSpace ℝ (Fin 2)) :
    w ∈ arcCone (rayAngle (Real.log ‖w‖)) (π - rayAngle (Real.log ‖w‖)) ↔
      graphFun (w 0) ≤ w 1 := by
  set f := rayAngle (Real.log ‖w‖) with hf
  obtain ⟨hf0, hf1⟩ := rayAngle_mem (Real.log ‖w‖)
  have hc := cos_rayAngle_pos (Real.log ‖w‖)
  rw [mem_arcCone_symm_iff hf0 (by linarith [Real.pi_pos])]
  have habs : (w 0 * Real.sin f ≤ w 1 * Real.cos f ∧ -(w 0 * Real.sin f) ≤ w 1 * Real.cos f) ↔
      |w 0| * Real.tan f ≤ w 1 := by
    rw [Real.tan_eq_sin_div_cos, ← mul_div_assoc, div_le_iff₀ hc,
      ← abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hf0 (by linarith [Real.pi_pos])),
      ← abs_mul, abs_le', abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi hf0 (by linarith [Real.pi_pos]))]
  rw [habs]
  rcases eq_or_ne (w 0) 0 with hu | hu
  · simp [hu, graphFun_zero]
  set a := |w 0| with ha
  have ha0 : 0 < a := abs_pos.2 hu
  set su := rayLogInv (Real.log a) with hsu
  have hw : ‖w‖ ^ 2 = a ^ 2 + w 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [ha, sq_abs]
  have hn : 0 < ‖w‖ := by
    rw [norm_pos_iff]
    intro h
    simp [h] at hu
  -- the horizontal coordinate of the point of the ray at radius `exp s`
  have hray : ∀ s, Real.exp (rayLog s) ^ 2 * (1 + Real.tan (rayAngle s) ^ 2) = Real.exp s ^ 2 := by
    intro s
    rw [rayLog, Real.exp_add, Real.exp_log (cos_rayAngle_pos s), Real.tan_eq_sin_div_cos]
    have := (cos_rayAngle_pos s).ne'
    field_simp
    linear_combination Real.sin_sq_add_cos_sq (rayAngle s)
  have hsu' : Real.exp (rayLog su) = a := by rw [hsu, rayLog_rayLogInv, Real.exp_log ha0]
  have htan : ∀ s, 0 ≤ Real.tan (rayAngle s) := fun s =>
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (rayAngle_mem s).1
      (by linarith [(rayAngle_mem s).2, Real.pi_pos])
  have hmono : ∀ {s t}, s ≤ t → Real.tan (rayAngle s) ≤ Real.tan (rayAngle t) := fun {s t} h =>
    Real.strictMonoOn_tan.monotoneOn
      ⟨by linarith [(rayAngle_mem s).1, Real.pi_pos], by linarith [(rayAngle_mem s).2, Real.pi_pos]⟩
      ⟨by linarith [(rayAngle_mem t).1, Real.pi_pos], by linarith [(rayAngle_mem t).2, Real.pi_pos]⟩
      (rayAngle_mono h)
  have hr := hray (Real.log ‖w‖)
  rw [Real.exp_log hn, hw, ← hf] at hr
  have hru := hray su
  rw [hsu'] at hru
  show a * Real.tan f ≤ w 1 ↔ a * Real.tan (rayAngle su) ≤ w 1
  constructor
  · intro h
    refine le_trans (mul_le_mul_of_nonneg_left (hmono (not_lt.1 fun hlt => ?_)) ha0.le) h
    have h1 := Real.exp_lt_exp.2 (rayLog_strictMono hlt)
    rw [hsu'] at h1
    have h2 := mul_self_le_mul_self (mul_nonneg ha0.le (htan _)) h
    have h4 : 0 < 1 + Real.tan f ^ 2 := by positivity
    nlinarith [mul_pos (sub_pos.2 (pow_lt_pow_left₀ h1 (Real.exp_pos _).le two_ne_zero)) h4]
  · intro h
    have h0 : 0 ≤ w 1 := (mul_nonneg ha0.le (htan _)).trans h
    have h2 := mul_self_le_mul_self (mul_nonneg ha0.le (htan _)) h
    have hs : su ≤ Real.log ‖w‖ := by
      rw [Real.le_log_iff_exp_le hn, ← pow_le_pow_iff_left₀ (Real.exp_pos _).le hn.le two_ne_zero,
        hw, ← hru]
      nlinarith
    have h1 := Real.exp_le_exp.2 (rayLog_strictMono.monotone hs)
    rw [hsu'] at h1
    have h3 := pow_le_pow_left₀ ha0.le h1 2
    have h5 : (a * Real.tan f) ^ 2 ≤ w 1 ^ 2 := by
      have h4 : 0 < 1 + Real.tan f ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right h3 h4.le]
    exact (pow_le_pow_iff_left₀ (mul_nonneg ha0.le (htan _)) h0 two_ne_zero).1 h5

/-- The angle by which the bisector of the sector `c` must turn to become vertical. -/
def uprightAngle (c : Fin 3) : ℝ := π / 6 - 2 * π * (c : ℝ) / 3

/-- The profile that opens the sector `c` to a half plane with the same bisector. -/
def spreadProfile (c : Fin 3) (θ : ℝ) : ℝ :=
  -(π / 12) - uprightAngle c / 2 + 1 / 2 * θ +
    2 * π / 3 * stairs (π / 6 - uprightAngle c, 2 * π / 3, θ) +
    π / 3 * stairs (5 * π / 6 - uprightAngle c, 4 * π / 3, θ)

theorem isProfile_spreadProfile (c : Fin 3) : AngleFamily.IsProfile (spreadProfile c) :=
  isProfile_linear_add_stairs (by norm_num) (by positivity) (by positivity)
    (by positivity) (by linarith [Real.pi_pos]) (by positivity) (by linarith [Real.pi_pos])
    (by ring)

/-- The family that spreads the sector `c` slowly as the radius falls. -/
def graphFamily (c : Fin 3) : AngleFamily where
  toFun p := p.2 + (1 - Real.smoothTransition (p.1 / graphSlowness)) * (spreadProfile c p.2 - p.2)
  contDiff := contDiff_snd.add ((contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_fst.div_const _))).mul
      (((isProfile_spreadProfile c).contDiff.comp contDiff_snd).sub contDiff_snd))
  deriv_pos s θ := by
    have hψ := isProfile_spreadProfile c
    set t := 1 - Real.smoothTransition (s / graphSlowness)
    have hd : HasDerivAt (fun x => x + t * (spreadProfile c x - x))
        (1 + t * (deriv (spreadProfile c) θ - 1)) θ :=
      (hasDerivAt_id θ).add
        (((hψ.contDiff.differentiable (by simp) θ).hasDerivAt.sub (hasDerivAt_id θ)).const_mul t)
    rw [show (fun x => (s, x).2 + (1 - Real.smoothTransition ((s, x).1 / graphSlowness)) *
      (spreadProfile c (s, x).2 - (s, x).2)) = fun x => x + t * (spreadProfile c x - x) from rfl,
      hd.deriv]
    have h0 := Real.smoothTransition.nonneg (s / graphSlowness)
    have h1 := Real.smoothTransition.le_one (s / graphSlowness)
    nlinarith [hψ.deriv_pos θ, mul_nonneg (sub_nonneg.2 h1) (hψ.deriv_pos θ).le]
  periodic s θ := by simp only [(isProfile_spreadProfile c).periodic]; ring
  eventually_id := ⟨graphSlowness, fun s hs θ => by
    simp [Real.smoothTransition.one_of_one_le ((one_le_div graphSlowness_pos).2 hs)]⟩

theorem graphFamily_right (c : Fin 3) (s : ℝ) :
    graphFamily c (s, π / 6 - uprightAngle c) = rayAngle s - uprightAngle c := by
  have := Real.pi_pos
  simp only [graphFamily, spreadProfile]
  rw [stairs_eq_zero (by linarith) (by linarith) (by linarith) le_rfl,
    stairs_eq_zero (by linarith) (by linarith) (by linarith) (by linarith), rayAngle]
  ring

theorem graphFamily_left (c : Fin 3) (s : ℝ) :
    graphFamily c (s, 5 * π / 6 - uprightAngle c) = π - rayAngle s - uprightAngle c := by
  have := Real.pi_pos
  simp only [graphFamily, spreadProfile]
  rw [stairs_eq_one (by linarith) (by linarith) (by linarith) (by linarith),
    stairs_eq_zero (by linarith) (by linarith) (by linarith) le_rfl, rayAngle]
  ring

/-- The turn of the plane that makes the bisector of the sector `c` vertical. -/
def upright (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planeEquiv (Complex.exp ((uprightAngle c : ℂ) * Complex.I) * planeEquiv.symm w)

theorem upright_polar (c : Fin 3) (r θ : ℝ) :
    upright c (Trisection.polar r θ) = Trisection.polar r (θ + uprightAngle c) := by
  rw [upright, ← planeEquiv_exp, LinearIsometryEquiv.symm_apply_apply, ← planeEquiv_exp,
    Complex.ofReal_add, add_mul, Complex.exp_add]
  congr 1
  ring

theorem norm_upright (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) : ‖upright c w‖ = ‖w‖ := by
  simp [upright, Complex.norm_exp_ofReal_mul_I]

theorem upright_mem_arcCone (c : Fin 3) {w : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} :
    upright c w ∈ arcCone (a + uprightAngle c) (b + uprightAngle c) ↔ w ∈ arcCone a b := by
  constructor
  · rintro ⟨r, θ, hr, h1, h2, e⟩
    refine ⟨r, θ - uprightAngle c, hr, by linarith, by linarith, ?_⟩
    have : upright c w = upright c (Trisection.polar r (θ - uprightAngle c)) := by
      rw [upright_polar, e]; congr 1; ring
    simpa [upright] using this
  · rintro ⟨r, θ, hr, h1, h2, rfl⟩
    exact ⟨r, θ + uprightAngle c, hr, by linarith, by linarith, upright_polar c r θ⟩

/-- **The image of the sector.** -/
theorem bendPlane_graphFamily_mem_iff (c : Fin 3) (w : EuclideanSpace ℝ (Fin 2)) :
    (graphFamily c).symm.bendPlane w ∈ Trisection.sector c ↔
      graphFun (upright c w 0) ≤ upright c w 1 := by
  have hr : ∀ s, (graphFamily c).symm (s, rayAngle s - uprightAngle c) = π / 6 - uprightAngle c :=
    fun s => by rw [← graphFamily_right c s, AngleFamily.symm_apply_apply]
  have hl : ∀ s, (graphFamily c).symm (s, π - rayAngle s - uprightAngle c) =
      5 * π / 6 - uprightAngle c :=
    fun s => by rw [← graphFamily_left c s, AngleFamily.symm_apply_apply]
  have hsec : Trisection.sector c =
      arcCone (π / 6 - uprightAngle c) (5 * π / 6 - uprightAngle c) := by
    rw [sector_eq_arcCone, uprightAngle]
    congr 1 <;> ring
  rw [hsec, bendPlane_mem_arcCone (hr _) (hl _), ← upright_mem_arcCone c,
    ← mem_arcCone_rayAngle_iff, norm_upright, sub_add_cancel, sub_add_cancel]

end HandleCalculus

end
