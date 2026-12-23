/-
The double points of the projection of the turned curve.
-/
import Canon.Lemmas.Knot.PretzelRibbon.Profile

/-!
# The double points of the turned curve

In the projection to the first two coordinates the turned curve crosses itself exactly where the
plane curve does, once on each side of the axis, and at the half turns of the stretch, on the
axis.  At each of these points the heights of the two passages and the turning of the velocities
are read off from the parameters.

## Main results

* `Knot.PretzelRibbon.doublePoint_cases`: these are all double points.
* `Knot.PretzelRibbon.column_crossing`, `Knot.PretzelRibbon.middle_crossing`: heights and
  velocities there.
-/

open Real Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Knot.PretzelRibbon

variable {k n : ℕ} {s : ℝ} {r : ℤ} {t : ℝ}

/-- The sign of a half of the knot. -/
def halfSign (h : Bool) : ℝ := if h then 1 else -1

/-- The parameter on a half of the knot of the parameter `t` of the plane curve. -/
def circlePoint (k : ℕ) (h : Bool) (t : ℝ) : ℝ :=
  if h then arccos (cos (t / 4) / cutRoot k) else 2 * π - arccos (cos (t / 4) / cutRoot k)

/-- The distance from the axis before the turn. -/
def reach (k : ℕ) (t : ℝ) : ℝ := √(level k - x k t)

/-- The rate of the parameter of the plane curve along the knot. -/
def rate (k : ℕ) (t : ℝ) : ℝ :=
  4 * cutRoot k / √(1 - cos (t / 4) ^ 2) * sin (arccos (cos (t / 4) / cutRoot k))

theorem halfSign_sq (h : Bool) : halfSign h ^ 2 = 1 := by cases h <;> simp [halfSign]

theorem halfSign_not (h : Bool) : halfSign (!h) = -halfSign h := by cases h <;> simp [halfSign]

theorem abs_ratio_lt (hk : 0 < k) (ht : t ∈ Ioo (eps k) (4 * π - eps k)) :
    cos (t / 4) / cutRoot k ∈ Ioo (-1 : ℝ) 1 := by
  have hc := cutRoot_pos hk
  have he := eps_pos (k := k)
  have h1 : cos (t / 4) < cutRoot k := cos_lt_cos_of_nonneg_of_le_pi (by linarith)
    (by linarith [ht.2]) (by linarith [ht.1])
  have h2 : -cutRoot k < cos (t / 4) := by
    rw [cutRoot, ← cos_pi_sub]
    exact cos_lt_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith) (by linarith [ht.2])
  exact ⟨by rw [lt_div_iff₀ hc]; linarith, by rw [div_lt_one hc]; exact h1⟩

theorem arccos_ratio_mem (hk : 0 < k) (ht : t ∈ Ioo (eps k) (4 * π - eps k)) :
    arccos (cos (t / 4) / cutRoot k) ∈ Ioo 0 π :=
  ⟨arccos_pos.2 (abs_ratio_lt hk ht).2, arccos_lt_pi.2 (abs_ratio_lt hk ht).1⟩

theorem cos_circlePoint (hk : 0 < k) (ht : t ∈ Ioo (eps k) (4 * π - eps k)) (h : Bool) :
    cos (circlePoint k h t) = cos (t / 4) / cutRoot k := by
  obtain ⟨h1, h2⟩ := abs_ratio_lt hk ht
  cases h <;> simp [circlePoint, cos_two_pi_sub, cos_arccos h1.le h2.le]

theorem sin_circlePoint (h : Bool) :
    sin (circlePoint k h t) = halfSign h * sin (arccos (cos (t / 4) / cutRoot k)) := by
  cases h <;> simp [circlePoint, halfSign, sin_two_pi_sub]

theorem param_circlePoint (hk : 0 < k) (ht : t ∈ Ioo (eps k) (4 * π - eps k)) (h : Bool) :
    param k (cos (circlePoint k h t)) = t := by
  rw [cos_circlePoint hk ht, param, mul_div_cancel₀ _ (cutRoot_pos hk).ne',
    arccos_cos (by linarith [ht.1, eps_pos (k := k)]) (by linarith [ht.2, eps_pos (k := k)])]
  ring

theorem reach_pos (hk : Odd k) (ht : t ∈ Ioo (eps k) (4 * π - eps k)) : 0 < reach k t :=
  sqrt_pos.2 (sub_pos.2 (x_lt_level hk ht.1 ht.2))

theorem side_circlePoint (hk : Odd k) (ht : t ∈ Ioo (eps k) (4 * π - eps k)) (h : Bool) :
    side k (circlePoint k h t) = halfSign h * reach k t := by
  have hsq : (halfSign h * side k (circlePoint k h t)) ^ 2 = reach k t ^ 2 := by
    rw [mul_pow, halfSign_sq, one_mul, side_sq hk, param_circlePoint hk.pos ht, reach,
      sq_sqrt (sub_nonneg.2 (x_lt_level hk ht.1 ht.2).le)]
  have hsin : 0 ≤ sin (arccos (cos (t / 4) / cutRoot k)) :=
    (sin_pos_of_pos_of_lt_pi (arccos_ratio_mem hk.pos ht).1
      (arccos_ratio_mem hk.pos ht).2).le
  have h0 : 0 ≤ halfSign h * side k (circlePoint k h t) := by
    rw [side, sin_circlePoint, show ∀ P e, halfSign h * (P * (halfSign h * e)) =
      halfSign h ^ 2 * (P * e) by intros; ring, halfSign_sq, one_mul]
    exact mul_nonneg (radius_pos hk (cos_mem_Icc _)).le hsin
  have := (sq_eq_sq₀ h0 (reach_pos hk ht).le).1 hsq
  rw [← this, ← mul_assoc, ← sq, halfSign_sq, one_mul]

theorem rate_pos (hk : 0 < k) (ht : t ∈ Ioo (eps k) (4 * π - eps k)) : 0 < rate k t := by
  have h := mem_domain hk (a := cos (t / 4) / cutRoot k)
    (Icc_subset_domain hk (Ioo_subset_Icc_self (abs_ratio_lt hk ht)))
  rw [mul_div_cancel₀ _ (cutRoot_pos hk).ne'] at h
  have : 0 < 1 - cos (t / 4) ^ 2 := by nlinarith [h.1, h.2]
  exact mul_pos (div_pos (by linarith [cutRoot_pos hk]) (sqrt_pos.2 this))
    (sin_pos_of_pos_of_lt_pi (arccos_ratio_mem hk ht).1 (arccos_ratio_mem hk ht).2)

theorem hasDerivAt_param_circlePoint (hk : 0 < k) (ht : t ∈ Ioo (eps k) (4 * π - eps k))
    (h : Bool) :
    HasDerivAt (fun u => param k (cos u)) (halfSign h * rate k t) (circlePoint k h t) := by
  refine (hasDerivAt_param_cos hk _).congr_deriv ?_
  rw [cos_circlePoint hk ht, sin_circlePoint, mul_div_cancel₀ _ (cutRoot_pos hk).ne', rate]
  ring

theorem hasDerivAt_side_circlePoint (hk : Odd k) (ht : t ∈ Ioo (eps k) (4 * π - eps k))
    (h : Bool) :
    HasDerivAt (side k) (-(dx k t * rate k t) / (2 * reach k t)) (circlePoint k h t) := by
  have hS : HasDerivAt (side k) (deriv (side k) (circlePoint k h t)) (circlePoint k h t) :=
    ((contDiff_side hk).differentiable (by simp) _).hasDerivAt
  have h1 : HasDerivAt (fun v => side k v ^ 2) _ (circlePoint k h t) := hS.pow 2
  have h2 : HasDerivAt (fun v => side k v ^ 2) _ (circlePoint k h t) :=
    (((hasDerivAt_x (k := k) _).comp _ (hasDerivAt_param_circlePoint hk.pos ht h)).const_sub
      (level k)).congr_of_eventuallyEq (Eventually.of_forall fun v => side_sq hk v)
  have h3 := h1.unique h2
  rw [side_circlePoint hk ht, param_circlePoint hk.pos ht] at h3
  norm_num at h3
  have hh : halfSign h ≠ 0 := by cases h <;> simp [halfSign]
  refine hS.congr_deriv ?_
  rw [eq_div_iff (by linarith [reach_pos hk ht] : 2 * reach k t ≠ 0)]
  refine mul_left_cancel₀ hh ?_
  linear_combination h3

/-! ### The coordinates and the velocities at a passage -/

/-- The first coordinate. -/
def across (k : ℕ) (s : ℝ) (r : ℤ) (u : ℝ) : ℝ := turnedCurve k s r u 0

/-- The second coordinate. -/
def upward (k : ℕ) (u : ℝ) : ℝ := z k (param k (cos u))

/-- The third coordinate, the height over the plane of projection. -/
def height (k : ℕ) (s : ℝ) (r : ℤ) (u : ℝ) : ℝ := turnedCurve k s r u 2

theorem turnedCurve_eq (u : ℝ) :
    turnedCurve k s r u = !₂[across k s r u, upward k u, height k s r u] := by
  ext i
  fin_cases i <;> simp [across, upward, height, turnedCurve]

theorem differentiable_across (hk : Odd k) : Differentiable ℝ (across k s r) :=
  ((contDiff_euclidean.1 (contDiff_turnedCurve hk)) 0).differentiable (by simp)

theorem differentiable_upward (hk : 0 < k) : Differentiable ℝ (upward k) :=
  (contDiff_z.comp (contDiff_param_cos hk)).differentiable (by simp)

theorem across_circlePoint (hk : Odd k) (ht : t ∈ Ioo (eps k) (4 * π - eps k)) (h : Bool) :
    across k s r (circlePoint k h t) =
      halfSign h * reach k t * cos (angle k r t) - depth k s t * sin (angle k r t) := by
  simp [across, turnedCurve, param_circlePoint hk.pos ht, side_circlePoint hk ht]

theorem height_circlePoint (hk : Odd k) (ht : t ∈ Ioo (eps k) (4 * π - eps k)) (h : Bool) :
    height k s r (circlePoint k h t) =
      halfSign h * reach k t * sin (angle k r t) + depth k s t * cos (angle k r t) := by
  simp [height, turnedCurve, param_circlePoint hk.pos ht, side_circlePoint hk ht]

theorem upward_circlePoint (hk : 0 < k) (ht : t ∈ Ioo (eps k) (4 * π - eps k)) (h : Bool) :
    upward k (circlePoint k h t) = z k t := by
  rw [upward, param_circlePoint hk ht]

theorem deriv_upward_circlePoint (hk : 0 < k) (ht : t ∈ Ioo (eps k) (4 * π - eps k)) (h : Bool) :
    deriv (upward k) (circlePoint k h t) = halfSign h * (dz k t * rate k t) := by
  have := (hasDerivAt_z (k := k) _).comp _ (hasDerivAt_param_circlePoint hk ht h)
  rw [param_circlePoint hk ht] at this
  exact this.deriv.trans (by ring)

/-- Off the stretch the first coordinate moves with the distance from the axis. -/
theorem deriv_across_off (hk : Odd k) (ht : t ∈ Ioo (eps k) (4 * π - eps k))
    (hoff : eta k < |t - 2 * π|) (h : Bool) :
    deriv (across k s r) (circlePoint k h t) =
      cos (angle k r t) * (-(dx k t * rate k t) / (2 * reach k t)) := by
  have hk0 := hk.pos
  have hp := param_circlePoint hk0 ht h
  have hc : ContinuousAt (fun v => param k (cos v)) (circlePoint k h t) :=
    (contDiff_param_cos hk0).continuous.continuousAt
  have hev : across k s r =ᶠ[𝓝 (circlePoint k h t)]
      fun v => side k v * cos (angle k r t) := by
    rcases lt_abs.1 hoff with hgt | hlt
    · filter_upwards [hc.eventually (eventually_gt_nhds
        (show 2 * π + eta k < param k (cos (circlePoint k h t)) by linarith))] with v hv
      have e := turnFrac_eq_one hk0 hv.le
      have e' := turnFrac_eq_one hk0 (show 2 * π + eta k ≤ t by linarith)
      simp [across, turnedCurve, angle, e, e', sin_int_mul_pi]
    · filter_upwards [hc.eventually (eventually_lt_nhds
        (show param k (cos (circlePoint k h t)) < 2 * π - eta k by linarith))] with v hv
      have e := turnFrac_eq_zero hk0 hv.le
      have e' := turnFrac_eq_zero hk0 (show t ≤ 2 * π - eta k by linarith)
      simp [across, turnedCurve, angle, e, e']
  rw [hev.deriv_eq, ((hasDerivAt_side_circlePoint hk ht h).mul_const _).deriv]
  ring

/-- Where the turn is by an odd multiple of a right angle the first coordinate moves with the
turn. -/
theorem deriv_across_middle (hk : Odd k) (ht : t ∈ Ioo (eps k) (4 * π - eps k))
    (hon : |t - 2 * π| < eta k) (hcos : cos (angle k r t) = 0) {d : ℝ}
    (hd : HasDerivAt (turnFrac k) d t) (h : Bool) :
    deriv (across k s r) (circlePoint k h t) =
      reach k t * sin (angle k r t) * ((r : ℝ) * π * d) * rate k t := by
  have hk0 := hk.pos
  have hp := param_circlePoint hk0 ht h
  have hev : across k s r =ᶠ[𝓝 (circlePoint k h t)]
      fun v => side k v * cos (angle k r (param k (cos v))) := by
    filter_upwards [(contDiff_param_cos hk0).continuous.continuousAt.eventually
      ((isOpen_lt (f := fun w : ℝ => |w - 2 * π|) (by fun_prop) continuous_const).mem_nhds
        (show |param k (cos (circlePoint k h t)) - 2 * π| < eta k by rw [hp]; exact hon))]
      with v hv
    simp [across, turnedCurve, depth_eq_zero (s := s) (le_of_lt hv)]
  have hA : HasDerivAt (fun v => angle k r (param k (cos v)))
      (-((r : ℝ) * π) * d * (halfSign h * rate k t)) (circlePoint k h t) :=
    HasDerivAt.comp (h₂ := angle k r) _ (by rw [hp]; exact hd.const_mul _)
      (hasDerivAt_param_circlePoint hk0 ht h)
  rw [hev.deriv_eq, ((hasDerivAt_side_circlePoint hk ht h).fun_mul hA.cos).deriv, hp, hcos,
    side_circlePoint hk ht]
  linear_combination reach k t * sin (angle k r t) * ((r : ℝ) * π * d) * rate k t *
    halfSign_sq h

/-- The turning of the velocity at a parameter into that at another. -/
def planarDet (k : ℕ) (s : ℝ) (r : ℤ) (u v : ℝ) : ℝ :=
  deriv (across k s r) u * deriv (upward k) v - deriv (upward k) u * deriv (across k s r) v

theorem crossAngle_mem (hk : 0 < k) {j : ℕ} (hj : j < k) :
    crossAngle k j ∈ Ioo (eps k) (4 * π - eps k) ∧
      crossAngle k j + 2 * π ∈ Ioo (eps k) (4 * π - eps k) ∧
      eta k < |crossAngle k j - 2 * π| ∧ eta k < |crossAngle k j + 2 * π - 2 * π| := by
  obtain ⟨h1, h2⟩ := crossAngle_bounds hk hj
  have h3 := two_mul_eta_lt_pi_div hk
  have hp := eta_pos (k := k)
  have he : eps k < π / k := by
    have h := eps_mul_le (k := k)
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    rw [lt_div_iff₀ hk']
    linarith [two_le_pi]
  have he' := eps_pos (k := k)
  have hpi := pi_pos
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [abs_of_neg (by linarith)]
    linarith
  · rw [add_sub_cancel_right, abs_of_pos (by linarith)]
    linarith

theorem midAngle_mem (hk : 0 < k) {i : ℕ} (hi : i < n) :
    midAngle k n i ∈ Ioo (eps k) (4 * π - eps k) := by
  have h := abs_lt.1 (abs_midAngle_sub_lt hk hi)
  have h2 := eta_lt_pi_div_four hk
  have h3 := eps_lt_pi_div_four hk
  exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

/-- The half of the other passage through a crossing of a column: the other half for odd `n`, the
same for even `n`. -/
def partnerHalf (n : ℕ) (h : Bool) : Bool := if n % 2 = 1 then !h else h

theorem partnerHalf_partnerHalf (h : Bool) : partnerHalf n (partnerHalf n h) = h := by
  unfold partnerHalf
  split_ifs <;> simp

theorem halfSign_partnerHalf (hn : r.natAbs = n) (h : Bool) :
    halfSign (partnerHalf n h) = (-1 : ℝ) ^ r * halfSign h := by
  rcases Int.even_or_odd r with hr | hr
  · rw [hr.neg_one_zpow, one_mul, partnerHalf, if_neg]
    rw [← hn, Nat.odd_iff.symm, Int.natAbs_odd, Int.not_odd_iff_even]
    exact hr
  · rw [hr.neg_one_zpow, partnerHalf,
      if_pos (hn ▸ Nat.odd_iff.1 (Int.natAbs_odd.2 hr)), halfSign_not]
    ring

theorem neg_one_zpow_sq (r : ℤ) : ((-1 : ℝ) ^ r) ^ 2 = 1 := by
  rcases Int.even_or_odd r with hr | hr <;> rw [hr.neg_one_zpow] <;> norm_num

/-- The angle of the turn at the two passages through a crossing of a column. -/
theorem angle_crossAngle (hk : 0 < k) {j : ℕ} (hj : j < k) :
    (cos (angle k r (crossAngle k j)) = 1 ∧ sin (angle k r (crossAngle k j)) = 0) ∧
      cos (angle k r (crossAngle k j + 2 * π)) = (-1 : ℝ) ^ r ∧
      sin (angle k r (crossAngle k j + 2 * π)) = 0 := by
  obtain ⟨h1, h2⟩ := crossAngle_bounds hk hj
  have h3 := two_mul_eta_lt_pi_div hk
  have hp := eta_pos (k := k)
  rw [angle, angle, turnFrac_eq_zero hk (by linarith), turnFrac_eq_one hk (by linarith), mul_one,
    mul_zero, cos_zero, sin_zero, cos_neg, sin_neg, sin_int_mul_pi, neg_zero, cos_int_mul_pi]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

theorem rho_crossAngle (hk : Odd k) {j : ℕ} :
    rho k (crossAngle k j) = 2 ∧ rho k (crossAngle k j + 2 * π) = 2 := by
  rw [rho_add_two_pi hk, rho, cos_crossAngle hk.pos]
  simp

theorem x_crossAngle (hk : Odd k) {j : ℕ} :
    x k (crossAngle k j + 2 * π) = x k (crossAngle k j) ∧
      z k (crossAngle k j + 2 * π) = z k (crossAngle k j) := by
  obtain ⟨h1, h2⟩ := rho_crossAngle hk (j := j)
  simp [x, z, h1, h2]

/-- The turning of the velocity of the plane curve at a crossing. -/
theorem turning_crossAngle (hk : Odd k) (j : ℕ) :
    (-1 : ℝ) ^ j * (dx k (crossAngle k j) * dz k (crossAngle k j + 2 * π) -
      dz k (crossAngle k j) * dx k (crossAngle k j + 2 * π)) = -(2 * eps k * k) := by
  obtain ⟨h1, h2⟩ := rho_crossAngle hk (j := j)
  have hd : drho k (crossAngle k j) = -(eps k * (k / 2) * (-1) ^ j) := by
    rw [drho, sin_crossAngle hk.pos]
  have hd' : drho k (crossAngle k j + 2 * π) = eps k * (k / 2) * (-1) ^ j := by
    rw [drho, show (k : ℝ) * (crossAngle k j + 2 * π) / 2 =
      k * crossAngle k j / 2 + (k : ℕ) * π by ring, sin_add_nat_mul_pi, sin_crossAngle hk.pos,
      hk.neg_one_pow]
    ring
  have e : ((-1 : ℝ) ^ j) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  simp only [dx, dz, h1, h2, hd, hd', cos_add_two_pi, sin_add_two_pi]
  linear_combination (-(2 * eps k * k) * ((-1 : ℝ) ^ j) ^ 2) *
    sin_sq_add_cos_sq (crossAngle k j) - (2 * eps k * k) * e

/-- **The crossings of the two columns**: the passage of the parameter `θ + 2π` lies on the side
`h` and that of `θ` on the side `partnerHalf n h`. -/
theorem column_crossing (hk : Odd k) (hn : r.natAbs = n) {j : ℕ} (hj : j < k) (h : Bool) :
    across k s r (circlePoint k h (crossAngle k j + 2 * π)) =
        across k s r (circlePoint k (partnerHalf n h) (crossAngle k j)) ∧
      upward k (circlePoint k h (crossAngle k j + 2 * π)) =
        upward k (circlePoint k (partnerHalf n h) (crossAngle k j)) ∧
      height k s r (circlePoint k h (crossAngle k j + 2 * π)) -
        height k s r (circlePoint k (partnerHalf n h) (crossAngle k j)) =
          -(s * (-1) ^ j * (3 * (-1 : ℝ) ^ r + 1)) ∧
      0 < halfSign h * (-1 : ℝ) ^ j *
        planarDet k s r (circlePoint k (partnerHalf n h) (crossAngle k j))
          (circlePoint k h (crossAngle k j + 2 * π)) := by
  obtain ⟨ha, hb, hoa, hob⟩ := crossAngle_mem hk.pos hj
  obtain ⟨⟨ca, sa⟩, cb, sb⟩ := angle_crossAngle (r := r) hk.pos hj
  have hε := neg_one_zpow_sq r
  obtain ⟨hx, hz⟩ := x_crossAngle hk (j := j)
  have hS : reach k (crossAngle k j + 2 * π) = reach k (crossAngle k j) := by
    rw [reach, reach, hx]
  obtain ⟨hYa, hYb⟩ := depth_crossAngle hk s hj
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [across_circlePoint hk hb, across_circlePoint hk ha, ca, sa, cb, sb, hS,
      halfSign_partnerHalf hn]
    ring
  · rw [upward_circlePoint hk.pos hb, upward_circlePoint hk.pos ha, hz]
  · rw [height_circlePoint hk hb, height_circlePoint hk ha, ca, sa, cb, sb, hYa, hYb]
    ring
  · have key : halfSign h * (-1 : ℝ) ^ j * planarDet k s r
          (circlePoint k (partnerHalf n h) (crossAngle k j))
          (circlePoint k h (crossAngle k j + 2 * π)) =
        halfSign h ^ 2 * (rate k (crossAngle k j) * rate k (crossAngle k j + 2 * π) /
          (2 * reach k (crossAngle k j))) * -((-1 : ℝ) ^ j *
            (dx k (crossAngle k j) * dz k (crossAngle k j + 2 * π) -
              dz k (crossAngle k j) * dx k (crossAngle k j + 2 * π))) := by
      rw [planarDet, deriv_across_off hk ha hoa, deriv_across_off hk hb hob,
        deriv_upward_circlePoint hk.pos ha, deriv_upward_circlePoint hk.pos hb, ca, cb, hS,
        halfSign_partnerHalf hn]
      linear_combination (halfSign h ^ 2 * (-1 : ℝ) ^ j * (rate k (crossAngle k j) *
        rate k (crossAngle k j + 2 * π) / (2 * reach k (crossAngle k j))) *
          (dz k (crossAngle k j) * dx k (crossAngle k j + 2 * π))) * hε
    rw [key, turning_crossAngle hk, halfSign_sq, one_mul, neg_neg]
    exact mul_pos (div_pos (mul_pos (rate_pos hk.pos ha) (rate_pos hk.pos hb))
      (by linarith [reach_pos hk ha]))
      (mul_pos (mul_pos two_pos eps_pos) (by exact_mod_cast hk.pos))

/-- The turn at a crossing of the stretch. -/
theorem angle_midAngle (hk : 0 < k) {i : ℕ} (hi : i < n) (hn : r.natAbs = n) :
    cos (angle k r (midAngle k n i)) = 0 ∧
      (r : ℝ) * sin (angle k r (midAngle k n i)) = -((n : ℝ) * (-1) ^ i) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le i) hi
  set σ : ℝ := if 0 < r then 1 else -1 with hσ
  have hr : (r : ℝ) = σ * n := by
    rw [hσ, ← hn]
    split_ifs with h
    · rw [one_mul, Nat.cast_natAbs, abs_of_pos h]
    · rw [Nat.cast_natAbs, abs_of_nonpos (not_lt.1 h)]
      push_cast
      ring
  have hA : angle k r (midAngle k n i) = -(σ * (π / 2 + (i : ℕ) * π)) := by
    rw [angle, midAngle_spec hk hi, hr]
    field_simp
    ring
  rw [hA, cos_neg, sin_neg, hr]
  rcases (show σ = 1 ∨ σ = -1 by rw [hσ]; split_ifs <;> simp) with h | h
  · rw [h, one_mul, one_mul, cos_add_nat_mul_pi, sin_add_nat_mul_pi, cos_pi_div_two,
      sin_pi_div_two]
    exact ⟨mul_zero _, by ring⟩
  · rw [h, neg_one_mul, neg_one_mul, cos_neg, sin_neg, cos_add_nat_mul_pi, sin_add_nat_mul_pi,
      cos_pi_div_two, sin_pi_div_two]
    exact ⟨mul_zero _, by ring⟩

/-- **The crossings of the stretch.** -/
theorem middle_crossing (hk : Odd k) {i : ℕ} (hi : i < n) (hn : r.natAbs = n) :
    across k s r (circlePoint k true (midAngle k n i)) =
        across k s r (circlePoint k false (midAngle k n i)) ∧
      upward k (circlePoint k true (midAngle k n i)) =
        upward k (circlePoint k false (midAngle k n i)) ∧
      (r : ℝ) * (-1) ^ i * (height k s r (circlePoint k true (midAngle k n i)) -
        height k s r (circlePoint k false (midAngle k n i))) < 0 ∧
      0 < (-1 : ℝ) ^ i * planarDet k s r (circlePoint k true (midAngle k n i))
        (circlePoint k false (midAngle k n i)) := by
  have hk0 := hk.pos
  have ht := midAngle_mem hk0 hi
  have hon := abs_midAngle_sub_lt hk0 hi
  obtain ⟨hc, hs⟩ := angle_midAngle (r := r) hk0 hi hn
  obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_turnFrac hk0
    ((midAngle_spec hk0 hi).symm ▸ midAngle_frac_mem hi)
  have hY := depth_eq_zero (k := k) (s := s) hon.le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le i) hi
  have e : ((-1 : ℝ) ^ i) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hS := reach_pos hk ht
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [across_circlePoint hk ht, across_circlePoint hk ht, hc, hY]
    ring
  · rw [upward_circlePoint hk0 ht, upward_circlePoint hk0 ht]
  · rw [height_circlePoint hk ht, height_circlePoint hk ht, hY]
    simp only [halfSign, if_true, Bool.false_eq_true, if_false]
    have key : (r : ℝ) * (-1) ^ i * (1 * reach k (midAngle k n i) *
        sin (angle k r (midAngle k n i)) + 0 * cos (angle k r (midAngle k n i)) -
        (-1 * reach k (midAngle k n i) * sin (angle k r (midAngle k n i)) +
          0 * cos (angle k r (midAngle k n i)))) = -(2 * n * reach k (midAngle k n i)) := by
      linear_combination (2 * (-1 : ℝ) ^ i * reach k (midAngle k n i)) * hs -
        2 * n * reach k (midAngle k n i) * e
    rw [key]
    nlinarith
  · rw [planarDet, deriv_across_middle hk ht hon hc hd', deriv_across_middle hk ht hon hc hd',
      deriv_upward_circlePoint hk0 ht, deriv_upward_circlePoint hk0 ht]
    simp only [halfSign, if_true, Bool.false_eq_true, if_false]
    have hdz : 0 < dz k (midAngle k n i) := one_pos.trans (one_lt_dz hk0
      (seven_tenths_le_cos_two_pi (hon.le.trans (eta_lt_pi_div_four hk0).le)))
    have hT := rate_pos hk0 ht
    have key : (-1 : ℝ) ^ i * (reach k (midAngle k n i) * sin (angle k r (midAngle k n i)) *
          ((r : ℝ) * π * d) * rate k (midAngle k n i) *
          (-1 * (dz k (midAngle k n i) * rate k (midAngle k n i))) -
        1 * (dz k (midAngle k n i) * rate k (midAngle k n i)) *
          (reach k (midAngle k n i) * sin (angle k r (midAngle k n i)) *
            ((r : ℝ) * π * d) * rate k (midAngle k n i))) =
        2 * n * (reach k (midAngle k n i) * π * d *
          rate k (midAngle k n i) ^ 2 * dz k (midAngle k n i)) := by
      linear_combination (-2 * (-1 : ℝ) ^ i * reach k (midAngle k n i) * π * d *
        rate k (midAngle k n i) ^ 2 * dz k (midAngle k n i)) * hs +
        (2 * n * reach k (midAngle k n i) * π * d *
        rate k (midAngle k n i) ^ 2 * dz k (midAngle k n i)) * e
    rw [key]
    positivity

/-- Two parameters with one point of the circle. -/
theorem same_of_param_side (hk : Odd k) {u v : ℝ} (hp : param k (cos u) = param k (cos v))
    (hs : side k u = side k v) : sin u = sin v ∧ cos u = cos v := by
  have hc := param_inj hk.pos (cos_mem_Icc u) (cos_mem_Icc v) hp
  rw [side, side, hc] at hs
  exact ⟨mul_left_cancel₀ (radius_pos hk (cos_mem_Icc v)).ne' hs, hc⟩

/-- A parameter is the point on its half of its parameter of the plane curve. -/
theorem same_circlePoint (hk : Odd k) (ht : t ∈ Ioo (eps k) (4 * π - eps k)) {u : ℝ} {h : Bool}
    (hp : param k (cos u) = t) (hsgn : 0 < halfSign h * side k u) :
    sin u = sin (circlePoint k h t) ∧ cos u = cos (circlePoint k h t) := by
  refine same_of_param_side hk (hp.trans (param_circlePoint hk.pos ht h).symm) ?_
  have hsq : side k u ^ 2 = reach k t ^ 2 := by
    rw [side_sq hk, hp, reach, sq_sqrt (sub_nonneg.2 (x_lt_level hk ht.1 ht.2).le)]
  have := (sq_eq_sq₀ hsgn.le (reach_pos hk ht).le).1
    (by rw [mul_pow, halfSign_sq, one_mul, hsq])
  rw [side_circlePoint hk ht, ← this, ← mul_assoc, ← sq, halfSign_sq, one_mul]

/-- An angle of the stretch at which the turn is by an odd multiple of a right angle. -/
theorem exists_eq_midAngle (hk : 0 < k) (hn : r.natAbs = n) (hn0 : 0 < n)
    (hc : cos (angle k r t) = 0) : ∃ i, i < n ∧ t = midAngle k n i := by
  have hf0 : 0 ≤ turnFrac k t := by
    unfold turnFrac
    split_ifs <;> first | exact le_rfl | exact zero_le_one | exact smoothTransition.nonneg _
  have hf1 : turnFrac k t ≤ 1 := by
    unfold turnFrac
    split_ifs <;> first | exact zero_le_one | exact le_rfl | exact smoothTransition.le_one _
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hc' : cos ((n : ℝ) * π * turnFrac k t) = 0 := by
    rw [← hc, angle, ← hn, Nat.cast_natAbs]
    rcases le_total 0 r with h | h
    · rw [abs_of_nonneg h, neg_mul, cos_neg]
    · rw [abs_of_nonpos h]
      push_cast
      ring_nf
  obtain ⟨j, hj⟩ := cos_eq_zero_iff.1 hc'
  have hf : turnFrac k t = (2 * (j : ℝ) + 1) / (2 * n) := by
    rw [eq_div_iff (by positivity)]
    exact mul_left_cancel₀ pi_ne_zero (by linear_combination 2 * hj)
  have hj0 : 0 ≤ j := by
    by_contra hlt
    have : (j : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt (not_le.1 hlt)
    rw [hf, le_div_iff₀ (by positivity)] at hf0
    linarith
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hj0
  push_cast at hf
  have hi : i < n := by
    by_contra hlt
    have : (n : ℝ) ≤ i := by exact_mod_cast not_lt.1 hlt
    rw [hf, div_le_one (by positivity)] at hf1
    linarith
  exact ⟨i, hi, eq_midAngle hk hi hf⟩

/-- **All double points**: two different points of the knot with one projection are the two
passages through a crossing of the stretch or of a column. -/
theorem doublePoint_cases (hk : Odd k) (hr : r ≠ 0) (hn : r.natAbs = n) {u v : ℝ}
    (hW : across k s r u = across k s r v) (hZ : upward k u = upward k v)
    (hne : ¬(sin u = sin v ∧ cos u = cos v)) :
    ∃ h h' t t', ((∃ i, i < n ∧ t = midAngle k n i ∧ t' = midAngle k n i ∧ h' = !h) ∨
        (∃ j : ℕ, j < k ∧ h' = partnerHalf n h ∧
          ((t = crossAngle k j ∧ t' = crossAngle k j + 2 * π) ∨
            (t = crossAngle k j + 2 * π ∧ t' = crossAngle k j)))) ∧
      (sin u = sin (circlePoint k h t) ∧ cos u = cos (circlePoint k h t)) ∧
      sin v = sin (circlePoint k h' t') ∧ cos v = cos (circlePoint k h' t') := by
  have hk0 := hk.pos
  have hn0 : 0 < n := hn ▸ Int.natAbs_pos.2 hr
  have hTu := param_mem hk0 (cos_mem_Icc u)
  have hTv := param_mem hk0 (cos_mem_Icc v)
  have hside : ∀ {a : ℝ} {t : ℝ}, param k (cos a) = t → t ∈ Ioo (eps k) (4 * π - eps k) →
      side k a ≠ 0 := fun {a t} hp ht h0 => by
    have := side_sq hk a
    rw [h0, hp] at this
    linarith [x_lt_level hk ht.1 ht.2]
  have hchoose : ∀ {a : ℝ}, side k a ≠ 0 → ∃ h, 0 < halfSign h * side k a := fun {a} h0 => by
    rcases lt_or_gt_of_ne h0 with h | h
    · exact ⟨false, by simp [halfSign]; linarith⟩
    · exact ⟨true, by simp [halfSign]; linarith⟩
  simp only [upward] at hZ
  simp only [across, turnedCurve, Matrix.cons_val_zero] at hW
  by_cases htt : param k (cos u) = param k (cos v)
  · -- one parameter of the plane curve: a crossing of the stretch
    rw [← htt] at hW
    have hsum : side k u + side k v = 0 := by
      have h2 : side k u ^ 2 = side k v ^ 2 := by rw [side_sq hk, side_sq hk, htt]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
      · exact absurd (same_of_param_side hk htt h) hne
      · linarith
    have hv : side k v = -side k u := by linarith
    have hu0 : side k u ≠ 0 := fun h0 =>
      hne (same_of_param_side hk htt (by rw [h0, hv, h0, neg_zero]))
    have hc : cos (angle k r (param k (cos u))) = 0 := by
      rw [hv] at hW
      exact (mul_eq_zero.1 (show side k u * cos (angle k r (param k (cos u))) = 0 by
        linarith)).resolve_left hu0
    obtain ⟨i, hi, hti⟩ := exists_eq_midAngle hk0 hn hn0 hc
    obtain ⟨h, h1⟩ := hchoose hu0
    exact ⟨h, !h, _, _, Or.inl ⟨i, hi, hti, hti, rfl⟩,
      same_circlePoint hk (hti ▸ midAngle_mem hk0 hi) rfl h1,
      same_circlePoint hk (hti ▸ midAngle_mem hk0 hi) htt.symm
        (by rwa [hv, halfSign_not, neg_mul_neg])⟩
  -- two parameters: not on the stretch, since it is seen from the line
  have hoff : ∀ {a b : ℝ}, z k (param k (cos a)) = z k (param k (cos b)) →
      param k (cos a) ≠ param k (cos b) →
      side k a * cos (angle k r (param k (cos a))) -
        depth k s (param k (cos a)) * sin (angle k r (param k (cos a))) =
      side k b * cos (angle k r (param k (cos b))) -
        depth k s (param k (cos b)) * sin (angle k r (param k (cos b))) →
      eta k < |param k (cos a) - 2 * π| := fun {a b} hz hab hw => by
    by_contra hle
    rw [not_lt] at hle
    have hm := param_mem hk0 (cos_mem_Icc b)
    have hv := x_lt_of_z_eq hk hle hm.1 hm.2 hz.symm (Ne.symm hab)
    rw [depth_eq_zero hle, zero_mul, sub_zero] at hw
    by_cases hb : |param k (cos b) - 2 * π| ≤ eta k
    · have he := eta_lt_pi_div_four hk0
      have hle' := abs_le.1 hle
      have hb' := abs_le.1 hb
      exact hab ((strictMonoOn_z hk0).injOn ⟨by linarith, by linarith⟩
        ⟨by linarith, by linarith⟩ hz)
    · have hs0 := sin_angle_eq_zero (r := r) hk0 (le_of_not_ge hb)
      rw [hs0, mul_zero, sub_zero] at hw
      have hsq : side k a ^ 2 * cos (angle k r (param k (cos a))) ^ 2 = side k b ^ 2 := by
        have hc : cos (angle k r (param k (cos b))) ^ 2 = 1 := by
          have := sin_sq_add_cos_sq (angle k r (param k (cos b)))
          rw [hs0] at this
          linarith
        rw [← mul_pow, hw, mul_pow, hc, mul_one]
      have h1 := cos_sq_le_one (angle k r (param k (cos a)))
      rw [side_sq hk, side_sq hk] at hsq
      have hnn : 0 ≤ level k - x k (param k (cos a)) := side_sq hk a ▸ sq_nonneg _
      nlinarith
  have hu : eta k < |param k (cos u) - 2 * π| := hoff hZ htt hW
  have hv : eta k < |param k (cos v) - 2 * π| := hoff hZ.symm (Ne.symm htt) hW.symm
  have hs1 := sin_angle_eq_zero (r := r) hk0 hu.le
  have hs2 := sin_angle_eq_zero (r := r) hk0 hv.le
  rw [hs1, hs2, mul_zero, mul_zero, sub_zero, sub_zero] at hW
  have hx : x k (param k (cos u)) = x k (param k (cos v)) := by
    have hc : ∀ {φ : ℝ}, sin φ = 0 → cos φ ^ 2 = 1 := fun {φ} h => by
      have := sin_sq_add_cos_sq φ
      rw [h] at this
      linarith
    have := congrArg (fun y : ℝ => y ^ 2) hW
    simp only [mul_pow, hc hs1, hc hs2, mul_one, side_sq hk] at this
    linarith
  have hfin : ∀ {a b : ℝ} {j : ℕ}, j < k → param k (cos a) = crossAngle k j →
      param k (cos b) = crossAngle k j + 2 * π →
      side k a * cos (angle k r (param k (cos a))) =
        side k b * cos (angle k r (param k (cos b))) →
      ∃ h, (sin a = sin (circlePoint k h (crossAngle k j)) ∧
          cos a = cos (circlePoint k h (crossAngle k j))) ∧
        sin b = sin (circlePoint k (partnerHalf n h) (crossAngle k j + 2 * π)) ∧
          cos b = cos (circlePoint k (partnerHalf n h) (crossAngle k j + 2 * π)) := by
    intro a b j hj e1 e2 hw
    obtain ⟨ha, hb, -, -⟩ := crossAngle_mem hk0 hj
    obtain ⟨⟨ca, -⟩, cb, -⟩ := angle_crossAngle (r := r) hk0 hj
    rw [e1, e2, ca, cb, mul_one] at hw
    obtain ⟨h, h1⟩ := hchoose (hside e1 ha)
    refine ⟨h, same_circlePoint hk ha e1 h1, same_circlePoint hk hb e2 ?_⟩
    rw [hw] at h1
    rw [halfSign_partnerHalf hn]
    linarith
  rcases le_total (param k (cos u)) (param k (cos v)) with hle | hle
  · rcases crossing_of_eq hk hTu hTv hx hZ hle with heq | ⟨j, hj, e1, e2⟩
    · exact absurd heq.symm htt
    · obtain ⟨h, h1, h2⟩ := hfin hj e1 e2 hW
      exact ⟨h, _, _, _, Or.inr ⟨j, hj, rfl, Or.inl ⟨rfl, rfl⟩⟩, h1, h2⟩
  · rcases crossing_of_eq hk hTv hTu hx.symm hZ.symm hle with heq | ⟨j, hj, e1, e2⟩
    · exact absurd heq htt
    · obtain ⟨h, h1, h2⟩ := hfin hj e1 e2 hW.symm
      exact ⟨partnerHalf n h, h, _, _,
        Or.inr ⟨j, hj, (partnerHalf_partnerHalf h).symm, Or.inr ⟨rfl, rfl⟩⟩, h2, h1⟩

end Knot.PretzelRibbon

end
