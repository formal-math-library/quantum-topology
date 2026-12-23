/-
A closed meridian curve whose outer arc is turned once about the axis.
-/
import Canon.Knot.LinkIsotopy
import Mathlib.Analysis.InnerProductSpace.PiL2
import Canon.Lemmas.Knot.CurveFamily
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A sweep-around loop

The knot consists of the segment from `(0, 0, -2)` to `(0, 0, 2)` and of an arc in a half-plane
of the axis, outside the ball of radius `2`.  Turning the half-plane once about the axis sweeps
the arc around the sphere of radius `2`.
-/

open scoped Manifold ContDiff
open Real Set

noncomputable section

namespace FoamCat.SweepAround.Witnesses

/-- The distance from the axis of the point of parameter `θ`. -/
def width (θ : ℝ) : ℝ := 20 * expNegInvGlue (sin θ)

/-- The height of the point of parameter `θ`. -/
def height (θ : ℝ) : ℝ := cos θ * (2 + sin θ)

/-- The point of parameter `θ` of the curve turned by the angle `φ` about the axis. -/
def point (φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[width θ * cos φ, width θ * sin φ, height θ]

theorem contDiff_width : ContDiff ℝ ∞ width :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp contDiff_sin)

theorem contDiff_height : ContDiff ℝ ∞ height :=
  contDiff_cos.mul (contDiff_const.add contDiff_sin)

theorem contDiff_point : ContDiff ℝ ∞ fun p : ℝ × ℝ => point p.1 p.2 := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact (contDiff_width.comp contDiff_snd).mul (contDiff_cos.comp contDiff_fst)
  · exact (contDiff_width.comp contDiff_snd).mul (contDiff_sin.comp contDiff_fst)
  · exact contDiff_height.comp contDiff_snd

theorem contDiff_point_apply (φ : ℝ) : ContDiff ℝ ∞ (point φ) := by
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact contDiff_width.mul contDiff_const
  · exact contDiff_width.mul contDiff_const
  · exact contDiff_height

theorem width_nonneg (θ : ℝ) : 0 ≤ width θ :=
  mul_nonneg (by norm_num) (expNegInvGlue.nonneg _)

theorem width_eq_zero_iff (θ : ℝ) : width θ = 0 ↔ sin θ ≤ 0 := by
  simp [width, expNegInvGlue.zero_iff_nonpos]

theorem width_pos {θ : ℝ} (h : 0 < sin θ) : 0 < width θ :=
  mul_pos (by norm_num) (expNegInvGlue.pos_of_pos h)

theorem width_of_pos {θ : ℝ} (h : 0 < sin θ) : width θ = 20 * exp (-(sin θ)⁻¹) := by
  simp [width, expNegInvGlue, not_le.2 h]

theorem width_periodic : Function.Periodic width (2 * π) := fun θ => by
  simp [width, sin_add_two_pi]

theorem height_periodic : Function.Periodic height (2 * π) := fun θ => by
  simp [height, sin_add_two_pi, cos_add_two_pi]

theorem hasDerivAt_height (θ : ℝ) :
    HasDerivAt height (1 - 2 * sin θ - 2 * sin θ ^ 2) θ := by
  refine ((hasDerivAt_cos θ).mul ((hasDerivAt_sin θ).const_add 2)).congr_deriv ?_
  linear_combination sin_sq_add_cos_sq θ

theorem hasDerivAt_width {θ : ℝ} (h : 0 < sin θ) :
    HasDerivAt width (20 * exp (-(sin θ)⁻¹) * (cos θ / sin θ ^ 2)) θ := by
  have h1 : HasDerivAt (fun x => 20 * exp (-(sin x)⁻¹))
      (20 * exp (-(sin θ)⁻¹) * (cos θ / sin θ ^ 2)) θ := by
    refine (((hasDerivAt_sin θ).inv h.ne').neg.exp.const_mul 20).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.inv_apply]
    ring
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_const continuous_sin).mem_nhds h] with x hx
  exact width_of_pos hx

/-- The quotient of height by width falls strictly along the outer arc. -/
theorem strictAntiOn_slope : StrictAntiOn (fun θ => height θ / width θ) (Ioo 0 π) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 π) ?_ ?_
  · exact contDiff_height.continuous.continuousOn.div contDiff_width.continuous.continuousOn
      fun θ hθ => (width_pos (sin_pos_of_mem_Ioo hθ)).ne'
  · rw [interior_Ioo]
    intro θ hθ
    have hs := sin_pos_of_mem_Ioo hθ
    have hd : HasDerivAt (fun θ => height θ / width θ) _ θ :=
      (hasDerivAt_height θ).div (hasDerivAt_width hs) (width_pos hs).ne'
    rw [hd.deriv, width_of_pos hs, height]
    refine div_neg_of_neg_of_pos ?_ (by positivity)
    have hE : 0 < 20 * exp (-(sin θ)⁻¹) := by positivity
    have key : (1 - 2 * sin θ - 2 * sin θ ^ 2) - cos θ * (2 + sin θ) * (cos θ / sin θ ^ 2) < 0 := by
      have h2 : cos θ * (2 + sin θ) * (cos θ / sin θ ^ 2) ≥ cos θ ^ 2 := by
        rw [ge_iff_le, show cos θ * (2 + sin θ) * (cos θ / sin θ ^ 2) =
          cos θ ^ 2 * (2 + sin θ) / sin θ ^ 2 by ring, le_div_iff₀ (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith [sin_sq_le_one θ]
      nlinarith [sin_sq_add_cos_sq θ]
    nlinarith [mul_neg_of_pos_of_neg hE key]

theorem height_sq (θ : ℝ) : height θ ^ 2 = (1 - sin θ ^ 2) * (2 + sin θ) ^ 2 := by
  rw [height]
  linear_combination (2 + sin θ) ^ 2 * sin_sq_add_cos_sq θ

/-- The outer arc is outside the ball of radius `2`. -/
theorem four_lt {θ : ℝ} (h : 0 < sin θ) : 4 < width θ ^ 2 + height θ ^ 2 := by
  rw [height_sq]
  have h1 := sin_le_one θ
  by_cases hs : sin θ ≤ 1 / 2
  · nlinarith [sq_nonneg (width θ), mul_nonneg h.le (sub_nonneg.2 hs), mul_pos h h,
      mul_nonneg (mul_nonneg h.le h.le) (sub_nonneg.2 hs)]
  · have h2 : (sin θ)⁻¹ < 2 := by
      rw [inv_lt_iff_one_lt_mul₀ h]
      linarith [not_le.1 hs]
    have h3 : exp 2 < 10 := by
      have := exp_one_lt_d9
      have h0 := exp_pos 1
      rw [show (2 : ℝ) = 1 + 1 by norm_num, exp_add]
      nlinarith
    have h4 : (1 / 10 : ℝ) < exp (-(sin θ)⁻¹) := by
      refine lt_trans ?_ (exp_lt_exp.2 (neg_lt_neg h2))
      rw [exp_neg, one_div]
      exact (inv_lt_inv₀ (by norm_num) (exp_pos _)).2 h3
    rw [width_of_pos h]
    have : 2 < 20 * exp (-(sin θ)⁻¹) := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 (sin_sq_le_one θ)) (sq_nonneg (2 + sin θ))]

/-- The inner segment is inside the ball of radius `2`. -/
theorem height_sq_le {θ : ℝ} (h : sin θ ≤ 0) : height θ ^ 2 ≤ 4 := by
  rw [height_sq]
  nlinarith [neg_one_le_sin θ, sq_nonneg (sin θ), sin_sq_le_one θ]

/-- The height rises strictly along the inner segment. -/
theorem strictMonoOn_height : StrictMonoOn height (Icc π (2 * π)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) contDiff_height.continuous.continuousOn ?_
  rw [interior_Icc]
  intro θ hθ
  rw [(hasDerivAt_height θ).deriv]
  have hn : sin θ < 0 := by
    rw [← sin_sub_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith [hθ.2]) (by linarith [hθ.1])
  nlinarith [neg_one_le_sin θ]

/-- Two parameters of one period with proportional points are equal. -/
theorem eq_of_ray {θ θ' c : ℝ} (hθ : θ ∈ Icc 0 π) (hθ' : θ' ∈ Icc 0 π) (hc : 0 < c)
    (hw : width θ = c * width θ') (hh : height θ = c * height θ') : θ = θ' := by
  have ends : ∀ x ∈ Icc (0 : ℝ) π, sin x = 0 → x = 0 ∨ x = π := by
    intro x hx h
    by_contra hne
    push Not at hne
    exact (sin_pos_of_mem_Ioo ⟨lt_of_le_of_ne hx.1 hne.1.symm, lt_of_le_of_ne hx.2 hne.2⟩).ne' h
  have hs0 : ∀ x ∈ Icc (0 : ℝ) π, 0 ≤ sin x := fun x hx => sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2
  rcases eq_or_lt_of_le (hs0 θ' hθ') with h' | h'
  · have hwθ : sin θ ≤ 0 := by
      rw [← width_eq_zero_iff, hw, (width_eq_zero_iff θ').2 h'.ge, mul_zero]
    rcases ends θ hθ (le_antisymm hwθ (hs0 θ hθ)) with rfl | rfl <;>
      rcases ends θ' hθ' h'.symm with rfl | rfl <;> simp [height] at hh ⊢ <;> linarith
  · have hwθ : 0 < sin θ := by
      refine lt_of_le_of_ne (hs0 θ hθ) fun h => ?_
      have := (width_eq_zero_iff θ).2 h.ge
      nlinarith [width_pos h', mul_pos hc (width_pos h')]
    have mem : ∀ x ∈ Icc (0 : ℝ) π, 0 < sin x → x ∈ Ioo 0 π := by
      intro x hx h
      refine ⟨lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_⟩ <;> rintro rfl <;> simp at h
    refine strictAntiOn_slope.injOn (mem θ hθ hwθ) (mem θ' hθ' h') ?_
    simp only [hw, hh]
    rw [mul_div_mul_left _ _ hc.ne']

/-- Positively proportional turned points have equal angle factor and proportional coordinates. -/
theorem coords_of_ray {φ φ' θ θ' c : ℝ} (hc : 0 < c) (h : point φ θ = c • point φ' θ') :
    width θ = c * width θ' ∧ height θ = c * height θ' ∧
      (0 < width θ' → cos φ = cos φ' ∧ sin φ = sin φ') := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp [point] at h0 h1 h2
  have hsq : width θ ^ 2 = (c * width θ') ^ 2 := by
    linear_combination (width θ * cos φ + c * (width θ' * cos φ')) * h0 +
      (width θ * sin φ + c * (width θ' * sin φ')) * h1 -
      width θ ^ 2 * sin_sq_add_cos_sq φ + (c * width θ') ^ 2 * sin_sq_add_cos_sq φ'
  have hw : width θ = c * width θ' :=
    (pow_left_inj₀ (width_nonneg θ) (mul_nonneg hc.le (width_nonneg θ')) (by norm_num)).1 hsq
  refine ⟨hw, h2, fun hp => ?_⟩
  have hcp : c * width θ' ≠ 0 := (mul_pos hc hp).ne'
  rw [hw] at h0 h1
  constructor <;> apply mul_left_cancel₀ hcp
  · linear_combination h0
  · linear_combination h1

/-- The turned curve closes up and has no double point. -/
theorem point_injective {φ θ θ' : ℝ} (hθ : θ ∈ Ico 0 (2 * π)) (hθ' : θ' ∈ Ico 0 (2 * π))
    (h : point φ θ = point φ θ') : θ = θ' := by
  obtain ⟨hw, hh, -⟩ := coords_of_ray one_pos (by rwa [one_smul] : point φ θ = (1 : ℝ) • point φ θ')
  have split : ∀ x ∈ Ico (0 : ℝ) (2 * π),
      x ∈ Icc 0 π ∨ (x ∈ Icc π (2 * π) ∧ sin x ≤ 0) := by
    intro x hx
    rcases le_total x π with h | h
    · exact .inl ⟨hx.1, h⟩
    · refine .inr ⟨⟨h, hx.2.le⟩, ?_⟩
      rw [← sin_sub_two_pi]
      exact sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [hx.2]) (by linarith)
  rcases split θ hθ with ha | ⟨ha, hsa⟩ <;> rcases split θ' hθ' with hb | ⟨hb, hsb⟩
  · exact eq_of_ray ha hb one_pos hw hh
  · exact eq_of_inner hb hsb ha (by linarith) (by linarith) hθ'.2 |>.symm
  · exact eq_of_inner ha hsa hb (by linarith) (by linarith) hθ.2
  · exact strictMonoOn_height.injOn ha hb (by linarith)
where
  /-- A point of the inner segment is an end of it if it lies on the outer arc. -/
  eq_of_inner {x y : ℝ} (hx : x ∈ Icc π (2 * π)) (hsx : sin x ≤ 0) (hy : y ∈ Icc 0 π)
      (hw : width x = width y) (hh : height x = height y) (hx' : x < 2 * π) : x = y := by
    have hsy : sin y ≤ 0 := by rwa [← width_eq_zero_iff, ← hw, width_eq_zero_iff]
    have hy0 : y = 0 ∨ y = π := by
      by_contra hne
      push Not at hne
      exact (sin_pos_of_mem_Ioo ⟨lt_of_le_of_ne hy.1 hne.1.symm,
        lt_of_le_of_ne hy.2 hne.2⟩).not_ge hsy
    rcases hy0 with rfl | rfl
    · exfalso
      have := strictMonoOn_height ⟨hx.1, hx.2⟩ ⟨by linarith [pi_pos], le_rfl⟩ hx'
      simp [height] at hh this
      linarith
    · exact strictMonoOn_height.injOn hx ⟨le_rfl, by linarith [pi_pos]⟩ hh

/-- The velocity of the turned curve vanishes nowhere. -/
theorem deriv_point_ne_zero (φ θ : ℝ) : deriv (point φ) θ ≠ 0 := by
  intro h
  have hd : DifferentiableAt ℝ (point φ) θ :=
    (contDiff_point_apply φ).differentiable (by simp) θ
  have hi : ∀ i, HasDerivAt (fun x => point φ x i) 0 θ := by
    intro i
    have := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt θ
      hd.hasDerivAt
    rw [h, map_zero] at this
    exact this
  have hh : (1 - 2 * sin θ - 2 * sin θ ^ 2) = 0 := (hasDerivAt_height θ).unique (hi 2)
  have hs : 0 < sin θ := by nlinarith [neg_one_le_sin θ]
  have hc : cos θ ≠ 0 := by
    intro hc
    have := sin_sq_add_cos_sq θ
    rw [hc] at this
    nlinarith [sin_le_one θ]
  have hw := hasDerivAt_width hs
  have h0 := (hw.mul_const (cos φ)).unique (hi 0)
  have h1 := (hw.mul_const (sin φ)).unique (hi 1)
  have hne : 20 * exp (-(sin θ)⁻¹) * (cos θ / sin θ ^ 2) ≠ 0 := by positivity
  rcases mul_eq_zero.1 h0 with h0 | h0
  · exact hne h0
  · rcases mul_eq_zero.1 h1 with h1 | h1
    · exact hne h1
    · have := sin_sq_add_cos_sq φ
      rw [h0, h1] at this
      norm_num at this

/-- The meridian knot turned by the angle `φ`. -/
def knot (φ : ℝ) : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 where
  toFun _ := point φ
  contMDiff' _ := contMDiff_iff_contDiff.2 (contDiff_point_apply φ)
  periodic' _ := fun θ => by simp [point, width_periodic θ, height_periodic θ]
  mfderiv_ne_zero' _ θ := by
    rw [mfderiv_eq_fderiv]
    intro h
    apply deriv_point_ne_zero φ θ
    rw [← fderiv_apply_one_eq_deriv]
    have h' : fderiv ℝ (point φ) θ = 0 := h
    rw [h']
    rfl
  injective' i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    have hp : Function.Periodic (point φ) (2 * π) := fun θ => by
      simp [point, width_periodic θ, height_periodic θ]
    have hpi : 0 < 2 * π := by positivity
    have hs : point φ (toIcoMod hpi 0 s) = point φ s := by
      rw [toIcoMod, zsmul_eq_mul]
      exact hp.sub_int_mul_eq _
    have ht : point φ (toIcoMod hpi 0 t) = point φ t := by
      rw [toIcoMod, zsmul_eq_mul]
      exact hp.sub_int_mul_eq _
    have hm : toIcoMod hpi 0 s = toIcoMod hpi 0 t := point_injective (φ := φ)
      (by simpa using toIcoMod_mem_Ico hpi 0 s) (by simpa using toIcoMod_mem_Ico hpi 0 t)
      (by rw [hs, ht]; exact h)
    refine ⟨toIcoDiv hpi 0 s - toIcoDiv hpi 0 t, ?_⟩
    have e1 := toIcoMod_add_toIcoDiv_zsmul hpi 0 s
    have e2 := toIcoMod_add_toIcoDiv_zsmul hpi 0 t
    simp only [zsmul_eq_mul] at e1 e2
    push_cast
    linarith

/-- The angle of the half-plane at the time `t`. -/
def angle (t : ℝ) : ℝ := 2 * π * smoothTransition (2 * t - 1 / 2)

theorem contDiff_angle : ContDiff ℝ ∞ angle :=
  contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))

theorem angle_of_le {t : ℝ} (h : t ≤ 1 / 4) : angle t = 0 := by
  rw [angle, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem angle_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : angle t = 2 * π := by
  rw [angle, smoothTransition.one_of_one_le (by linarith), mul_one]

theorem point_angle_of_ge {t : ℝ} (h : 3 / 4 ≤ t) (θ : ℝ) : point (angle t) θ = point 0 θ := by
  simp [point, angle_of_ge h]

/-- The loop that turns the half-plane once about the axis. -/
def loop : Knot.Link.Isotopy (knot 0) (knot 0) where
  toFun t := knot (angle t)
  contMDiff' _ := Knot.Link.contMDiff_prod_iff_contDiff.2
    (contDiff_point.comp ((contDiff_angle.comp contDiff_fst).prodMk contDiff_snd))
  start' := ⟨1 / 4, by norm_num, fun t ht => by rw [angle_of_le ht.le]⟩
  finish' := ⟨1 / 4, by norm_num, fun t ht => Knot.Link.ext fun _ θ => by
    show point (angle t) θ = point (angle 1) θ
    rw [point_angle_of_ge (by linarith), point_angle_of_ge (by norm_num)]⟩
  isReparametrization' := ⟨1, fun _ => id, fun _ => ⟨contDiff_id, fun _ => by simp, fun _ => rfl,
    fun θ => point_angle_of_ge (by norm_num) θ⟩⟩

/-- The distance of a turned point from the centre. -/
theorem dist_point (φ θ : ℝ) :
    dist (point φ θ) 0 = Real.sqrt (width θ ^ 2 + height θ ^ 2) := by
  rw [dist_zero_right, EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three, point]
  linear_combination width θ ^ 2 * sin_sq_add_cos_sq φ

/-- The outer arc keeps off the open ball, ends included. -/
theorem dist_point_pos (φ θ : ℝ) (hθ : θ ∈ Icc 0 π) : 2 ≤ dist (point φ θ) 0 := by
  rw [dist_point]
  refine Real.le_sqrt_of_sq_le ?_
  rcases eq_or_lt_of_le (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) with h | h
  · rw [height_sq, ← h]
    nlinarith [sq_nonneg (width θ)]
  · linarith [four_lt h]

/-- The smooth transition rises strictly on the unit interval. -/
theorem smoothTransition_strictMonoOn : StrictMonoOn smoothTransition (Icc 0 1) := by
  have he : StrictMonoOn expNegInvGlue (Ici 0) := by
    intro x hx y _ hxy
    have hy : 0 < y := lt_of_le_of_lt hx hxy
    rcases eq_or_lt_of_le (mem_Ici.1 hx) with rfl | hx'
    · rw [expNegInvGlue.zero]
      exact expNegInvGlue.pos_of_pos hy
    · simp only [expNegInvGlue, not_le.2 hx', not_le.2 hy, if_false]
      exact exp_lt_exp.2 (neg_lt_neg ((inv_lt_inv₀ hy hx').2 hxy))
  intro x hx y hy hxy
  have h1 := he hx.1 hy.1 hxy
  have h2 := he (show (0 : ℝ) ≤ 1 - y by linarith [hy.2]) (show (0 : ℝ) ≤ 1 - x by linarith [hx.2])
    (by linarith)
  have px := Real.smoothTransition.pos_denom x
  have py := Real.smoothTransition.pos_denom y
  have n1 := expNegInvGlue.nonneg x
  have n2 := expNegInvGlue.nonneg (1 - y)
  simp only [smoothTransition]
  rw [div_lt_div_iff₀ px py]
  nlinarith [mul_nonneg n1 n2]

/-- During the motion every angle in `[0, 2π)` occurs exactly once. -/
theorem existsUnique_angle {α : ℝ} (hα : α ∈ Ico 0 (2 * π)) :
    ∃! t, t ∈ Ico (1 / 4 : ℝ) (3 / 4) ∧ angle t = α := by
  have hc : Continuous angle := contDiff_angle.continuous
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4) hc.continuousOn
    (show α ∈ Icc (angle (1 / 4)) (angle (3 / 4)) by
      rw [angle_of_le le_rfl, angle_of_ge le_rfl]
      exact ⟨hα.1, hα.2.le⟩)
  have ht' : t ∈ Ico (1 / 4 : ℝ) (3 / 4) := by
    refine ⟨ht.1, lt_of_le_of_ne ht.2 ?_⟩
    rintro rfl
    rw [angle_of_ge le_rfl] at he
    linarith [hα.2]
  refine ⟨t, ⟨ht', he⟩, fun t' ⟨h', he'⟩ => ?_⟩
  have hst : smoothTransition (2 * t' - 1 / 2) = smoothTransition (2 * t - 1 / 2) :=
    mul_left_cancel₀ (by positivity : 2 * π ≠ 0) (he'.trans he.symm)
  have := smoothTransition_strictMonoOn.injOn ⟨by linarith [h'.1], by linarith [h'.2]⟩
    ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ hst
  linarith

/-- An angle in one period is fixed by its cosine and sine. -/
theorem eq_of_cos_sin {α β : ℝ} (hα : α ∈ Ico 0 (2 * π)) (hβ : β ∈ Ico 0 (2 * π))
    (hc : cos α = cos β) (hs : sin α = sin β) : α = β := by
  refine sub_eq_zero.1 ?_
  refine (cos_eq_one_iff_of_lt_of_lt (by linarith [hα.1, hβ.2]) (by linarith [hα.2, hβ.1])).1 ?_
  rw [cos_sub, hc, hs]
  linear_combination sin_sq_add_cos_sq β

/-- Every point of the unit circle has an angle in one period. -/
theorem exists_angle {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1) :
    ∃ α ∈ Ico 0 (2 * π), cos α = x ∧ sin α = y := by
  have hx : -1 ≤ x ∧ x ≤ 1 := ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg y]⟩
  have hs : sin (arccos x) = |y| := by
    rw [sin_arccos, ← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  rcases le_or_gt 0 y with hy | hy
  · exact ⟨arccos x, ⟨arccos_nonneg x, by linarith [arccos_le_pi x, pi_pos]⟩,
      cos_arccos hx.1 hx.2, by rw [hs, abs_of_nonneg hy]⟩
  · refine ⟨2 * π - arccos x, ⟨by linarith [arccos_le_pi x, pi_pos], ?_⟩, ?_, ?_⟩
    · have : 0 < arccos x := by
        refine arccos_pos.2 (lt_of_le_of_ne hx.2 ?_)
        rintro rfl
        nlinarith
      linarith
    · rw [cos_two_pi_sub, cos_arccos hx.1 hx.2]
    · rw [sin_two_pi_sub, hs, abs_of_neg hy, neg_neg]

end FoamCat.SweepAround.Witnesses

end
