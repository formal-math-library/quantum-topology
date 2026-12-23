/-
The profile of the symmetric position of `P(p, r, -p)`, and the turned curve.
-/
import Canon.Lemmas.Knot.PretzelRibbon.Twist
import Canon.Lemmas.Knot.RibbonDisc.Turned

/-!
# The profile and the turned curve

The arc of the plane curve between its two cuts, with its depth, is folded along the cutting line:
this gives the profile of a symmetric knot.  On the twisted stretch the symmetric pairs of points
are turned about the middle of their segments by the angle `-r π` times the twist fraction.  The
depth is the coordinate that is not projected, so the turned curve is read from the plane of the
first two coordinates.

## Main results

* `Knot.PretzelRibbon.exists_isRibbonKnot_turnedCurve`: the turned curve is a ribbon knot.
* `Knot.PretzelRibbon.turnedCurve_immersion`: its projection is an immersion.
-/

open Real Set Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace Knot.PretzelRibbon

variable {k : ℕ} {s : ℝ} {r : ℤ}

/-- The value of `cos (t / 4)` at the first cut. -/
def cutRoot (k : ℕ) : ℝ := cos (eps k / 4)

/-- The parameter of the plane curve at `a = cos` of the parameter of the knot. -/
def param (k : ℕ) (a : ℝ) : ℝ := 4 * arccos (cutRoot k * a)

/-- The angle of the turn. -/
def angle (k : ℕ) (r : ℤ) (t : ℝ) : ℝ := -((r : ℝ) * π) * turnFrac k t

/-- The square root factor of the distance from the cutting line. -/
def radius (k : ℕ) (a : ℝ) : ℝ := √(2 * cutRoot k ^ 2 * quotient k (2 * cutRoot k ^ 2 * a ^ 2 - 1))

/-- The profile: the square root factor of the distance from the line, the height, and the depth
as it is after the turn. -/
def profile (k : ℕ) (s : ℝ) (r : ℤ) (a : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[radius k a, z k (param k a), depth k s (param k a) * cos (angle k r (param k a))]

theorem cutRoot_pos (hk : 0 < k) : 0 < cutRoot k :=
  cos_pos_of_mem_Ioo ⟨by linarith [eps_pos (k := k), pi_pos],
    by linarith [eps_lt_pi_div_four hk, pi_pos]⟩

theorem cutRoot_lt_one (hk : 0 < k) : cutRoot k < 1 := by
  rw [cutRoot, ← cos_zero]
  exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [eps_lt_pi_div_four hk, pi_pos])
    (by linarith [eps_pos (k := k)])

theorem one_lt_inv_cutRoot (hk : 0 < k) : 1 < (cutRoot k)⁻¹ :=
  (one_lt_inv₀ (cutRoot_pos hk)).2 (cutRoot_lt_one hk)

theorem mem_domain (hk : 0 < k) {a : ℝ} (ha : a ∈ Ioo (-(cutRoot k)⁻¹) (cutRoot k)⁻¹) :
    cutRoot k * a ∈ Ioo (-1 : ℝ) 1 := by
  have h := cutRoot_pos hk
  have h1 := mul_lt_mul_of_pos_left ha.1 h
  have h2 := mul_lt_mul_of_pos_left ha.2 h
  rw [mul_neg, mul_inv_cancel₀ h.ne'] at h1
  rw [mul_inv_cancel₀ h.ne'] at h2
  exact ⟨h1, h2⟩

theorem Icc_subset_domain (hk : 0 < k) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    a ∈ Ioo (-(cutRoot k)⁻¹) (cutRoot k)⁻¹ :=
  ⟨by linarith [one_lt_inv_cutRoot hk, ha.1], by linarith [one_lt_inv_cutRoot hk, ha.2]⟩

theorem cos_param_div_two (hk : 0 < k) {a : ℝ} (ha : a ∈ Ioo (-(cutRoot k)⁻¹) (cutRoot k)⁻¹) :
    cos (param k a / 2) = 2 * cutRoot k ^ 2 * a ^ 2 - 1 := by
  obtain ⟨h1, h2⟩ := mem_domain hk ha
  rw [show param k a / 2 = 2 * arccos (cutRoot k * a) by rw [param]; ring, cos_two_mul,
    cos_arccos h1.le h2.le]
  ring

theorem cutCos_eq : cutCos k = 2 * cutRoot k ^ 2 - 1 := by
  rw [cutCos, cutRoot, show eps k / 2 = 2 * (eps k / 4) by ring, cos_two_mul]

theorem factor_pos (hk : Odd k) {a : ℝ} (ha : a ∈ Ioo (-(cutRoot k)⁻¹) (cutRoot k)⁻¹) :
    0 < 2 * cutRoot k ^ 2 * quotient k (2 * cutRoot k ^ 2 * a ^ 2 - 1) := by
  have h := cutRoot_pos hk.pos
  have hd := cos_param_div_two hk.pos ha
  exact mul_pos (by positivity) (quotient_pos hk (hd ▸ neg_one_le_cos _) (hd ▸ cos_le_one _))

theorem radius_pos (hk : Odd k) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) : 0 < radius k a :=
  sqrt_pos.2 (factor_pos hk (Icc_subset_domain hk.pos ha))

theorem hasDerivAt_param (hk : 0 < k) {a : ℝ} (ha : a ∈ Ioo (-(cutRoot k)⁻¹) (cutRoot k)⁻¹) :
    HasDerivAt (param k) (-(4 * cutRoot k) / √(1 - (cutRoot k * a) ^ 2)) a := by
  obtain ⟨h1, h2⟩ := mem_domain hk ha
  refine (((hasDerivAt_arccos h1.ne' h2.ne).comp a
    ((hasDerivAt_id a).const_mul (cutRoot k))).const_mul 4).congr_deriv ?_
  simp
  ring

theorem param_deriv_ne_zero (hk : 0 < k) {a : ℝ}
    (ha : a ∈ Ioo (-(cutRoot k)⁻¹) (cutRoot k)⁻¹) :
    -(4 * cutRoot k) / √(1 - (cutRoot k * a) ^ 2) ≠ 0 := by
  obtain ⟨h1, h2⟩ := mem_domain hk ha
  have : 0 < 1 - (cutRoot k * a) ^ 2 := by nlinarith
  exact div_ne_zero (by linarith [cutRoot_pos hk]) (sqrt_pos.2 this).ne'

theorem contDiffOn_param (hk : 0 < k) :
    ContDiffOn ℝ ∞ (param k) (Ioo (-(cutRoot k)⁻¹) (cutRoot k)⁻¹) := by
  intro a ha
  obtain ⟨h1, h2⟩ := mem_domain hk ha
  exact (contDiffAt_const.mul ((contDiffAt_arccos h1.ne' h2.ne).comp a
    (contDiffAt_const.mul contDiffAt_id))).contDiffWithinAt

theorem contDiffOn_radius (hk : Odd k) :
    ContDiffOn ℝ ∞ (radius k) (Ioo (-(cutRoot k)⁻¹) (cutRoot k)⁻¹) :=
  ((contDiff_const.mul (((xPoly k) /ₘ (Polynomial.X - Polynomial.C (cutCos k))).contDiff_aeval ∞
    |>.comp (by fun_prop : ContDiff ℝ ∞ fun a : ℝ => 2 * cutRoot k ^ 2 * a ^ 2 - 1)))
    ).contDiffOn.sqrt fun _ ha => (factor_pos hk ha).ne'

theorem contDiff_angle (hk : 0 < k) : ContDiff ℝ ∞ (angle k r) :=
  contDiff_const.mul (contDiff_turnFrac hk)

theorem contDiffOn_profile (hk : Odd k) :
    ContDiffOn ℝ ∞ (profile k s r) (Ioo (-(cutRoot k)⁻¹) (cutRoot k)⁻¹) := by
  have hT := contDiffOn_param hk.pos
  refine contDiffOn_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiffOn_radius hk
  · exact contDiff_z.comp_contDiffOn hT
  · exact ((contDiff_depth s).comp_contDiffOn hT).mul
      ((contDiff_cos.comp (contDiff_angle hk.pos)).comp_contDiffOn hT)

/-- The squared distance of the knot from its plane is the distance from the cutting line. -/
theorem sq_radius_eq (hk : Odd k) {a : ℝ} (ha : a ∈ Ioo (-(cutRoot k)⁻¹) (cutRoot k)⁻¹) :
    radius k a ^ 2 * (1 - a ^ 2) = level k - x k (param k a) := by
  rw [radius, sq_sqrt (factor_pos hk ha).le, level_sub_x, cos_param_div_two hk.pos ha, cutCos_eq]
  ring

theorem param_mem (hk : 0 < k) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    param k a ∈ Icc (eps k) (4 * π - eps k) := by
  have h := cutRoot_pos hk
  have he : arccos (cutRoot k) = eps k / 4 :=
    arccos_cos (by linarith [eps_pos (k := k)]) (by linarith [eps_lt_pi_div_four hk, pi_pos])
  have hlo : eps k / 4 ≤ arccos (cutRoot k * a) := he ▸ antitone_arccos (by nlinarith [ha.2])
  have hhi : arccos (cutRoot k * a) ≤ π - eps k / 4 := by
    rw [← he, ← arccos_neg]
    exact antitone_arccos (by nlinarith [ha.1])
  constructor <;> unfold param <;> linarith

theorem param_inj (hk : 0 < k) {a a' : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) (ha' : a' ∈ Icc (-1 : ℝ) 1)
    (h : param k a = param k a') : a = a' := by
  obtain ⟨h1, h2⟩ := mem_domain hk (Icc_subset_domain hk ha)
  obtain ⟨h1', h2'⟩ := mem_domain hk (Icc_subset_domain hk ha')
  unfold param at h
  have hc := congrArg cos (mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0) h)
  rw [cos_arccos h1.le h2.le, cos_arccos h1'.le h2'.le] at hc
  exact mul_left_cancel₀ (cutRoot_pos hk).ne' hc

/-! ### The turn -/

/-- Off the twisted stretch the turn is by a whole multiple of `π`. -/
theorem sin_angle_eq_zero (hk : 0 < k) {t : ℝ} (h : eta k ≤ |t - 2 * π|) :
    sin (angle k r t) = 0 := by
  rcases le_abs.1 h with h | h
  · rw [angle, turnFrac_eq_one hk (by linarith), mul_one, sin_neg, sin_int_mul_pi, neg_zero]
  · rw [angle, turnFrac_eq_zero hk (by linarith), mul_zero, sin_zero]

/-- The turn moves the depth only where it vanishes. -/
theorem depth_mul_sin_angle (hk : 0 < k) (s : ℝ) (r : ℤ) (t : ℝ) :
    depth k s t * sin (angle k r t) = 0 := by
  rcases le_total |t - 2 * π| (eta k) with h | h
  · rw [depth_eq_zero h, zero_mul]
  · rw [sin_angle_eq_zero hk h, mul_zero]

/-! ### The turned curve -/

/-- The first coordinate before the turn, along the knot. -/
def side (k : ℕ) (u : ℝ) : ℝ := radius k (cos u) * sin u

/-- The turned curve. -/
def turnedCurve (k : ℕ) (s : ℝ) (r : ℤ) (u : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[side k u * cos (angle k r (param k (cos u))) -
      depth k s (param k (cos u)) * sin (angle k r (param k (cos u))),
    z k (param k (cos u)),
    side k u * sin (angle k r (param k (cos u))) +
      depth k s (param k (cos u)) * cos (angle k r (param k (cos u)))]

theorem contDiff_side (hk : Odd k) : ContDiff ℝ ∞ (side k) :=
  ((contDiffOn_radius hk).comp_contDiff contDiff_cos fun u =>
    Icc_subset_domain hk.pos (cos_mem_Icc u)).mul contDiff_sin

theorem contDiff_param_cos (hk : 0 < k) : ContDiff ℝ ∞ fun u => param k (cos u) :=
  (contDiffOn_param hk).comp_contDiff contDiff_cos fun u => Icc_subset_domain hk (cos_mem_Icc u)

theorem contDiff_turnedCurve (hk : Odd k) : ContDiff ℝ ∞ (turnedCurve k s r) := by
  have hS := contDiff_side hk
  have hT := contDiff_param_cos hk.pos
  have hA := (contDiff_angle (r := r) hk.pos).comp hT
  have hY := (contDiff_depth (k := k) s).comp hT
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact (hS.mul (contDiff_cos.comp hA)).sub (hY.mul (contDiff_sin.comp hA))
  · exact contDiff_z.comp hT
  · exact (hS.mul (contDiff_sin.comp hA)).add (hY.mul (contDiff_cos.comp hA))

/-- The squared first coordinate before the turn is the distance from the cutting line. -/
theorem side_sq (hk : Odd k) (u : ℝ) :
    side k u ^ 2 = level k - x k (param k (cos u)) := by
  rw [← sq_radius_eq hk (Icc_subset_domain hk.pos (cos_mem_Icc u)), side, mul_pow,
    sin_sq]

theorem hasDerivAt_param_cos (hk : 0 < k) (u : ℝ) :
    HasDerivAt (fun u => param k (cos u))
      (-(4 * cutRoot k) / √(1 - (cutRoot k * cos u) ^ 2) * -sin u) u :=
  (hasDerivAt_param hk (Icc_subset_domain hk (cos_mem_Icc u))).comp u (hasDerivAt_cos u)

theorem sin_ne_zero_of_stretch (hk : 0 < k) {u : ℝ}
    (h : |param k (cos u) - 2 * π| < π / 4) : sin u ≠ 0 := by
  intro hs
  have hpi := pi_pos
  have he := eps_lt_pi_div_four hk
  have hroot : arccos (cutRoot k) = eps k / 4 :=
    arccos_cos (by linarith [eps_pos (k := k)]) (by linarith)
  have h' := abs_lt.1 h
  rcases sin_eq_zero_iff_cos_eq.1 hs with hc | hc
  · rw [hc, param, mul_one, hroot] at h'
    linarith
  · rw [hc, param, show cutRoot k * -1 = -cutRoot k by ring, arccos_neg, hroot] at h'
    linarith

/-- The projection of the turned curve is an immersion. -/
theorem turnedCurve_immersion (hk : Odd k) (u : ℝ) :
    deriv (fun v => turnedCurve k s r v 0) u ≠ 0 ∨
      deriv (fun v => turnedCurve k s r v 1) u ≠ 0 := by
  have hk0 := hk.pos
  have hT := hasDerivAt_param_cos hk0 u
  have hZ : HasDerivAt (fun v => turnedCurve k s r v 1)
      (dz k (param k (cos u)) *
        (-(4 * cutRoot k) / √(1 - (cutRoot k * cos u) ^ 2) * -sin u)) u :=
    ((hasDerivAt_z (param k (cos u))).comp u hT).congr_of_eventuallyEq
      (Eventually.of_forall fun v => by simp [turnedCurve])
  have hT0 := param_deriv_ne_zero hk0 (Icc_subset_domain hk0 (cos_mem_Icc u))
  by_cases hmid : |param k (cos u) - 2 * π| ≤ eta k
  · refine Or.inr ?_
    have hw : |param k (cos u) - 2 * π| < π / 4 := hmid.trans_lt (eta_lt_pi_div_four hk0)
    rw [hZ.deriv]
    exact mul_ne_zero (one_pos.trans (one_lt_dz hk0 (seven_tenths_le_cos_two_pi hw.le))).ne'
      (mul_ne_zero hT0 (neg_ne_zero.2 (sin_ne_zero_of_stretch hk0 hw)))
  -- off the stretch the turn is locally constant
  rw [not_le] at hmid
  have hev : (fun v => turnedCurve k s r v 0) =ᶠ[𝓝 u]
      fun v => side k v * cos (angle k r (param k (cos u))) := by
    rcases lt_abs.1 hmid with hgt | hlt
    · filter_upwards [(contDiff_param_cos hk0).continuous.continuousAt.eventually
        (eventually_gt_nhds (show 2 * π + eta k < param k (cos u) by linarith))] with v hv
      have e := turnFrac_eq_one hk0 hv.le
      have e' := turnFrac_eq_one hk0 (show 2 * π + eta k ≤ param k (cos u) by linarith)
      simp [turnedCurve, angle, e, e', sin_int_mul_pi]
    · filter_upwards [(contDiff_param_cos hk0).continuous.continuousAt.eventually
        (eventually_lt_nhds (show param k (cos u) < 2 * π - eta k by linarith))] with v hv
      have e := turnFrac_eq_zero hk0 hv.le
      have e' := turnFrac_eq_zero hk0 (show param k (cos u) ≤ 2 * π - eta k by linarith)
      simp [turnedCurve, angle, e, e']
  have hc : cos (angle k r (param k (cos u))) ≠ 0 := by
    intro h0
    have := sin_sq_add_cos_sq (angle k r (param k (cos u)))
    rw [h0, sin_angle_eq_zero hk0 hmid.le] at this
    norm_num at this
  have hS : HasDerivAt (side k) (deriv (side k) u) u :=
    ((contDiff_side hk).differentiable (by simp) u).hasDerivAt
  rw [hev.deriv_eq, (hS.mul_const _).deriv, hZ.deriv]
  by_contra hcon
  obtain ⟨hW, hZ0⟩ := not_or.1 hcon
  rw [not_not] at hW hZ0
  replace hW := (mul_eq_zero.1 hW).resolve_right hc
  by_cases hsin : sin u = 0
  · -- at the ends the side has the velocity `± P₀`
    have hP : HasDerivAt (fun v => radius k (cos v))
        (deriv (radius k) (cos u) * -sin u) u :=
      ((((contDiffOn_radius hk).contDiffAt
        (isOpen_Ioo.mem_nhds (Icc_subset_domain hk0 (cos_mem_Icc u)))).differentiableAt
          (by simp)).hasDerivAt).comp (h₂ := radius k) u (hasDerivAt_cos u)
    have := (hS.unique (hP.mul (hasDerivAt_sin u)))
    rw [hW, hsin] at this
    simp at this
    rcases this with h0 | h0
    · exact (radius_pos hk (cos_mem_Icc u)).ne' h0
    · have := sin_sq_add_cos_sq u
      rw [hsin, h0] at this
      norm_num at this
  · have hz0 : dz k (param k (cos u)) = 0 :=
      (mul_eq_zero.1 hZ0).resolve_right (mul_ne_zero hT0 (neg_ne_zero.2 hsin))
    have h1 : HasDerivAt (fun v => side k v ^ 2) _ u := hS.pow 2
    have h2 : HasDerivAt (fun v => side k v ^ 2) _ u :=
      (((hasDerivAt_x (k := k) _).comp u hT).const_sub (level k)).congr_of_eventuallyEq
        (Eventually.of_forall fun v => side_sq hk v)
    have h3 := h1.unique h2
    rw [hW, mul_zero, eq_comm, neg_eq_zero] at h3
    exact ((velocity_ne_zero hk0 _).resolve_right (not_not.2 hz0))
      ((mul_eq_zero.1 h3).resolve_right (mul_ne_zero hT0 (neg_ne_zero.2 hsin)))

/-- The squared distance from the plane is Morse. -/
theorem offPlane_morse (hk : Odd k) {a : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1) :
    deriv (RibbonSpun.offPlane (profile k s r)) a ≠ 0 ∨
      deriv (deriv (RibbonSpun.offPlane (profile k s r))) a ≠ 0 := by
  have hk0 := hk.pos
  have haI := Icc_subset_domain hk0 ha
  set T' : ℝ → ℝ := fun a => -(4 * cutRoot k) / √(1 - (cutRoot k * a) ^ 2) with hT'
  have hd : ∀ᶠ b in 𝓝 a, HasDerivAt (RibbonSpun.offPlane (profile k s r))
      (-(dx k (param k b) * T' b)) b := by
    filter_upwards [isOpen_Ioo.mem_nhds haI] with b hb
    refine (((hasDerivAt_x (k := k) _).comp b (hasDerivAt_param hk0 hb)).const_sub (level k))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hb] with c hc
    exact sq_radius_eq hk hc
  rw [hd.self_of_nhds.deriv]
  by_cases h0 : dx k (param k a) = 0
  · refine Or.inr ?_
    have hev : deriv (RibbonSpun.offPlane (profile k s r)) =ᶠ[𝓝 a]
        fun b => -(dx k (param k b) * T' b) := hd.mono fun b hb => hb.deriv
    have hT'd : DifferentiableAt ℝ T' a := by
      have hpos : 0 < 1 - (cutRoot k * a) ^ 2 := by
        have := mem_domain hk0 haI
        nlinarith [this.1, this.2]
      exact (differentiableAt_const _).div ((DifferentiableAt.sqrt (by fun_prop) hpos.ne'))
        (sqrt_pos.2 hpos).ne'
    have h2 := ((((hasDerivAt_dx (k := k) _).comp a (hasDerivAt_param hk0 haI))).mul
      hT'd.hasDerivAt).neg
    rw [hev.deriv_eq, show deriv (fun b => -(dx k (param k b) * T' b)) a = _ from h2.deriv]
    simp only [Function.comp_apply, h0, zero_mul, add_zero, neg_ne_zero]
    have hT0 : T' a ≠ 0 := param_deriv_ne_zero hk0 haI
    exact mul_ne_zero (mul_ne_zero (ddx_ne_zero hk0 h0) hT0) hT0
  · exact Or.inl (neg_ne_zero.2 (mul_ne_zero h0 (param_deriv_ne_zero hk0 haI)))

/-- The point of the plane curve and the size of the depth determine the parameter. -/
theorem eq_of_sq_depth_eq (hk : Odd k) {a a' : ℝ} (ha : a ∈ Icc (-1 : ℝ) 1)
    (ha' : a' ∈ Icc (-1 : ℝ) 1) (hz : z k (param k a) = z k (param k a'))
    (hx : x k (param k a) = x k (param k a')) (hd : depth k s (param k a) ^ 2 =
      depth k s (param k a') ^ 2) (hs : s ≠ 0) : a = a' := by
  have hk0 := hk.pos
  refine param_inj hk0 ha ha' ?_
  have key : ∀ {t t' : ℝ}, t ∈ Icc (eps k) (4 * π - eps k) → t' ∈ Icc (eps k) (4 * π - eps k) →
      x k t = x k t' → z k t = z k t' → depth k s t ^ 2 = depth k s t' ^ 2 → t ≤ t' → t = t' := by
    intro t t' hT hT' hx hz hY hle
    rcases crossing_of_eq hk hT hT' hx hz hle with heq | ⟨j, hj, e1, e2⟩
    · exact heq.symm
    · rw [e1, e2, (depth_crossAngle hk s hj).1, (depth_crossAngle hk s hj).2] at hY
      have : s ^ 2 = 0 := by
        have e : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linear_combination (-1 / 8 : ℝ) * hY - s ^ 2 * e
      exact absurd (pow_eq_zero_iff two_ne_zero |>.1 this) hs
  have hT := param_mem hk0 ha
  have hT' := param_mem hk0 ha'
  rcases le_total (param k a) (param k a') with hle | hle
  · exact key hT hT' hx hz hd hle
  · exact (key hT' hT hx.symm hz.symm hd.symm hle).symm

/-- **The turned curve is a ribbon knot.** -/
theorem exists_isRibbonKnot_turnedCurve (hk : Odd k) (hs : s ≠ 0) (r : ℤ) :
    ∃ K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ u, K 0 u = turnedCurve k s r u) ∧ IsRibbonKnot K.toSphere := by
  have hk0 := hk.pos
  set φ : ℝ → ℝ := fun a => angle k r (param k a) with hφ
  have hoff : ∀ {a}, a ∈ Icc (-1 : ℝ) 1 →
      RibbonSpun.offPlane (profile k s r) a = level k - x k (param k a) := fun ha =>
    sq_radius_eq hk (Icc_subset_domain hk0 ha)
  have hwin : ∀ {a}, sin (φ a) ≠ 0 → |param k a - 2 * π| < eta k := fun h => by
    by_contra hn
    exact h (sin_angle_eq_zero hk0 (not_lt.1 hn))
  have hsep : RibbonSpun.IsSeparated (profile k s r) φ := by
    intro a ha a' ha' h hz he
    have h1 := hwin h
    refine param_inj hk0 ha ha' ?_
    by_contra hne
    have hv := x_lt_of_z_eq hk h1.le (param_mem hk0 ha').1 (param_mem hk0 ha').2 hz.symm
      (Ne.symm hne)
    rw [hoff ha, hoff ha'] at he
    nlinarith [sq_nonneg (profile k s r a' 2)]
  have hinj : RibbonSpun.IsArcInjective (profile k s r) := by
    intro a ha a' ha' hz hY he
    rw [hoff ha, hoff ha'] at he
    have hx : x k (param k a) = x k (param k a') := by linarith
    refine eq_of_sq_depth_eq hk ha ha' hz hx ?_ hs
    have hc : ∀ t, depth k s t ^ 2 = (depth k s t * cos (angle k r t)) ^ 2 := fun t => by
      linear_combination -(depth k s t ^ 2) * sin_sq_add_cos_sq (angle k r t) +
        depth k s t * sin (angle k r t) * depth_mul_sin_angle hk0 s r t
    rw [hc, hc (param k a')]
    exact congrArg (· ^ 2) hY
  have hw : RibbonSpun.IsWindowed (profile k s r) φ := by
    intro a ha
    have hcont : ContinuousAt (param k) a :=
      (contDiffOn_param hk0).continuousOn.continuousAt
        (isOpen_Ioo.mem_nhds (Icc_subset_domain hk0 ha))
    rcases le_or_gt (eta k) |param k a - 2 * π| with h | h
    · refine Or.inl ?_
      filter_upwards [hcont.eventually (eventually_turnFrac_eq hk0 h)] with b hb
      simp only [hφ, angle, hb]
      exact sin_angle_eq_zero (r := r) hk0 h
    · refine Or.inr ⟨?_, ?_⟩
      · filter_upwards [hcont.eventually ((isOpen_lt (f := fun t : ℝ => |t - 2 * π|) (by fun_prop)
          continuous_const).mem_nhds h)] with b hb
        simp [profile, depth_eq_zero (le_of_lt hb)]
      · have hd : HasDerivAt (fun b => profile k s r b 1) _ a :=
          (hasDerivAt_z (param k a)).comp a (hasDerivAt_param hk0 (Icc_subset_domain hk0 ha))
        rw [hd.deriv]
        exact mul_ne_zero (one_pos.trans (one_lt_dz hk0 (seven_tenths_le_cos_two_pi
          (h.trans (eta_lt_pi_div_four hk0)).le))).ne'
            (param_deriv_ne_zero hk0 (Icc_subset_domain hk0 ha))
  have hreg : ∀ a ∈ Ioo (-1 : ℝ) 1, deriv (fun b => profile k s r b 1) a ≠ 0 ∨
      deriv (fun b => profile k s r b 2) a ≠ 0 ∨
        deriv (RibbonSpun.offPlane (profile k s r)) a ≠ 0 := by
    intro a ha
    have haI := Icc_subset_domain hk0 (Ioo_subset_Icc_self ha)
    have hd1 : HasDerivAt (fun b => profile k s r b 1) _ a :=
      (hasDerivAt_z (param k a)).comp a (hasDerivAt_param hk0 haI)
    have hd3 : HasDerivAt (RibbonSpun.offPlane (profile k s r)) _ a :=
      ((((hasDerivAt_x (k := k) _).comp a (hasDerivAt_param hk0 haI)).const_sub (level k))
        ).congr_of_eventuallyEq (by
          filter_upwards [isOpen_Ioo.mem_nhds haI] with c hc using sq_radius_eq hk hc)
    rw [hd1.deriv, hd3.deriv]
    rcases velocity_ne_zero hk0 (param k a) with h | h
    · exact Or.inr (Or.inr (neg_ne_zero.2 (mul_ne_zero h (param_deriv_ne_zero hk0 haI))))
    · exact Or.inl (mul_ne_zero h (param_deriv_ne_zero hk0 haI))
  obtain ⟨K, hK, hR⟩ := exists_isRibbonKnot_turned (one_lt_inv_cutRoot hk0)
    (contDiffOn_profile hk)
    ((contDiff_angle hk0).comp_contDiffOn (contDiffOn_param hk0))
    (fun a ha => radius_pos hk ha) (fun a ha => offPlane_morse hk ha) hreg hinj hw hsep
  refine ⟨K, fun u => ?_, hR⟩
  rw [hK]
  have h0 := depth_mul_sin_angle hk0 s r (param k (cos u))
  ext i
  fin_cases i <;> simp [RibbonSpun.turnedCurve, turnedCurve, profile, side, h0] <;> ring

end Knot.PretzelRibbon

end
