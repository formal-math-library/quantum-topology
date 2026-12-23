/-
A round circle that meets a sphere at an angle, and its outer arc dragged around the sphere.
-/
import Canon.Lemmas.FoamCategories.SweepMeridian

/-!
# A sweep around a sphere that the link meets at an angle

The circle of radius `5` with centre `(3, 0, 0)` in the plane of the first and the third coordinate
leaves the ball of radius `4` about the origin at its poles, and not along the radius.  Its outer
arc is turned once about the vertical axis, except near the ends, which stay where they are.
-/

open scoped Manifold ContDiff
open Real Set

noncomputable section

namespace FoamCat.SweepAround.Witnesses

/-- The part of the turn that the point of parameter `θ` takes: none near the ends of the outer arc
and all of it further away. -/
def hold (θ : ℝ) : ℝ := smoothTransition (4 * cos θ + 2)

/-- The point of parameter `θ` of the circle when its outer arc is turned by the angle `φ`. -/
def circlePoint (φ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(3 + 5 * cos θ) * (1 - hold θ + hold θ * cos φ), (3 + 5 * cos θ) * (hold θ * sin φ),
    5 * sin θ]

theorem hold_of_le {θ : ℝ} (h : cos θ ≤ -(1 / 2)) : hold θ = 0 :=
  smoothTransition.zero_of_nonpos (by linarith)

theorem hold_of_ge {θ : ℝ} (h : -(1 / 4) ≤ cos θ) : hold θ = 1 :=
  smoothTransition.one_of_one_le (by linarith)

theorem hold_nonneg (θ : ℝ) : 0 ≤ hold θ := smoothTransition.nonneg _

theorem hold_le_one (θ : ℝ) : hold θ ≤ 1 := smoothTransition.le_one _

theorem contDiff_hold : ContDiff ℝ ∞ hold :=
  smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_cos).add contDiff_const)

theorem contDiff_circlePoint : ContDiff ℝ ∞ fun p : ℝ × ℝ => circlePoint p.1 p.2 := by
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => hold p.2 := contDiff_hold.comp contDiff_snd
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => 3 + 5 * cos p.2 :=
    contDiff_const.add (contDiff_const.mul (contDiff_cos.comp contDiff_snd))
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact hw.mul ((contDiff_const.sub h2).add (h2.mul (contDiff_cos.comp contDiff_fst)))
  · exact hw.mul (h2.mul (contDiff_sin.comp contDiff_fst))
  · exact contDiff_const.mul (contDiff_sin.comp contDiff_snd)

theorem contDiff_circlePoint_apply (φ : ℝ) : ContDiff ℝ ∞ (circlePoint φ) := by
  have hw : ContDiff ℝ ∞ fun θ => 3 + 5 * cos θ :=
    contDiff_const.add (contDiff_const.mul contDiff_cos)
  rw [contDiff_piLp]
  intro i
  fin_cases i
  · exact hw.mul ((contDiff_const.sub contDiff_hold).add (contDiff_hold.mul contDiff_const))
  · exact hw.mul (contDiff_hold.mul contDiff_const)
  · exact contDiff_const.mul contDiff_sin

theorem circlePoint_periodic (φ : ℝ) : Function.Periodic (circlePoint φ) (2 * π) := fun θ => by
  simp [circlePoint, hold, cos_add_two_pi, sin_add_two_pi]

/-- At the start and after a full turn the curve is the round circle. -/
theorem circlePoint_zero (θ : ℝ) : circlePoint 0 θ = !₂[3 + 5 * cos θ, 0, 5 * sin θ] := by
  simp [circlePoint]

theorem circlePoint_two_pi (θ : ℝ) : circlePoint (2 * π) θ = circlePoint 0 θ := by
  simp [circlePoint]

/-- The distance from the axis does not grow. -/
theorem width_sq_le (φ θ : ℝ) :
    ((3 + 5 * cos θ) * (1 - hold θ + hold θ * cos φ)) ^ 2 +
      ((3 + 5 * cos θ) * (hold θ * sin φ)) ^ 2 ≤ (3 + 5 * cos θ) ^ 2 := by
  have h0 := hold_nonneg θ
  have h1 := hold_le_one θ
  have key : (1 - hold θ + hold θ * cos φ) ^ 2 + (hold θ * sin φ) ^ 2 ≤ 1 := by
    have := mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 (cos_le_one φ))
    have e : (1 - hold θ + hold θ * cos φ) ^ 2 + (hold θ * sin φ) ^ 2 =
        1 - 2 * (hold θ * (1 - hold θ) * (1 - cos φ)) := by
      linear_combination hold θ ^ 2 * sin_sq_add_cos_sq φ
    linarith
  nlinarith [mul_le_mul_of_nonneg_left key (sq_nonneg (3 + 5 * cos θ))]

theorem norm_sq_circlePoint (φ θ : ℝ) : ‖circlePoint φ θ‖ ^ 2 =
    ((3 + 5 * cos θ) * (1 - hold θ + hold θ * cos φ)) ^ 2 +
      ((3 + 5 * cos θ) * (hold θ * sin φ)) ^ 2 + (5 * sin θ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

/-- The outer arc keeps outside the ball. -/
theorem four_lt_norm_circlePoint (φ : ℝ) {θ : ℝ} (h : -(3 / 5) < cos θ) :
    4 < ‖circlePoint φ θ‖ := by
  have key : 16 < ‖circlePoint φ θ‖ ^ 2 := by
    rw [norm_sq_circlePoint]
    have hs := sin_sq_add_cos_sq θ
    rcases le_or_gt (-(1 / 4)) (cos θ) with hc | hc
    · rw [hold_of_ge hc]
      have : ((3 + 5 * cos θ) * (1 - 1 + 1 * cos φ)) ^ 2 + ((3 + 5 * cos θ) * (1 * sin φ)) ^ 2 =
          (3 + 5 * cos θ) ^ 2 := by
        linear_combination (3 + 5 * cos θ) ^ 2 * sin_sq_add_cos_sq φ
      rw [this]
      nlinarith
    · nlinarith [sq_nonneg ((3 + 5 * cos θ) * (1 - hold θ + hold θ * cos φ)),
        sq_nonneg ((3 + 5 * cos θ) * (hold θ * sin φ))]
  nlinarith [norm_nonneg (circlePoint φ θ)]

/-- The rest of the circle lies in the ball and stands still. -/
theorem circlePoint_of_le (φ : ℝ) {θ : ℝ} (h : cos θ ≤ -(3 / 5)) :
    ‖circlePoint 0 θ‖ ≤ 4 ∧ circlePoint φ θ = circlePoint 0 θ := by
  refine ⟨?_, by simp [circlePoint, hold_of_le (show cos θ ≤ -(1 / 2) by linarith)]⟩
  have key : ‖circlePoint 0 θ‖ ^ 2 ≤ 16 := by
    rw [norm_sq_circlePoint]
    have hs := sin_sq_add_cos_sq θ
    simp only [cos_zero, sin_zero]
    nlinarith
  nlinarith [norm_nonneg (circlePoint 0 θ)]

theorem circlePoint_injective {φ θ θ' : ℝ} (h : circlePoint φ θ = circlePoint φ θ') :
    ∃ k : ℤ, θ - θ' = k * (2 * π) := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
  simp only [circlePoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h0 h1 h2
  have hs : sin θ = sin θ' := by linarith
  have far : ∀ {x y : ℝ}, 0 < cos x → cos y = -cos x →
      (3 + 5 * cos x) * (1 - hold x + hold x * cos φ) =
        (3 + 5 * cos y) * (1 - hold y + hold y * cos φ) →
      (3 + 5 * cos x) * (hold x * sin φ) = (3 + 5 * cos y) * (hold y * sin φ) → False := by
    intro x y hx hxy e0 e1
    have hy := width_sq_le φ y
    rw [← e0, ← e1, hold_of_ge (by linarith)] at hy
    have : ((3 + 5 * cos x) * (1 - 1 + 1 * cos φ)) ^ 2 + ((3 + 5 * cos x) * (1 * sin φ)) ^ 2 =
        (3 + 5 * cos x) ^ 2 := by
      linear_combination (3 + 5 * cos x) ^ 2 * sin_sq_add_cos_sq φ
    rw [this, hxy] at hy
    nlinarith
  have hc : cos θ = cos θ' := by
    have e : (cos θ - cos θ') * (cos θ + cos θ') = 0 := by
      linear_combination sin_sq_add_cos_sq θ - sin_sq_add_cos_sq θ' - (sin θ + sin θ') * hs
    rcases mul_eq_zero.1 e with e | e
    · linarith
    rcases lt_trichotomy (cos θ) 0 with h | h | h
    · exact (far (x := θ') (y := θ) (by linarith) (by linarith) h0.symm h1.symm).elim
    · linarith
    · exact (far h (by linarith) h0 h1).elim
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, by rw [hk]; ring⟩

theorem deriv_circlePoint_ne_zero (φ θ : ℝ) : deriv (circlePoint φ) θ ≠ 0 := by
  intro h
  have hd : HasDerivAt (circlePoint φ) 0 θ := by
    rw [← h]
    exact ((contDiff_circlePoint_apply φ).differentiable (by simp) θ).hasDerivAt
  have hi : ∀ i, HasDerivAt (fun x => circlePoint φ x i) 0 θ := by
    intro i
    have := (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp_hasDerivAt θ hd
    rw [map_zero] at this
    exact this
  have hc : cos θ = 0 := by
    have := ((hasDerivAt_sin θ).const_mul 5).unique (hi 2)
    linarith
  have hs := sin_sq_add_cos_sq θ
  have hev : ∀ᶠ x in nhds θ, hold x = 1 := by
    filter_upwards [continuous_cos.continuousAt.eventually_mem
      (Ioi_mem_nhds (show -(1 / 4) < cos θ by rw [hc]; norm_num))] with x hx
    exact hold_of_ge (le_of_lt hx)
  have hw : HasDerivAt (fun x => 3 + 5 * cos x) (5 * (-sin θ)) θ :=
    ((hasDerivAt_cos θ).const_mul 5).const_add 3
  have h0 := (hw.mul_const (cos φ)).unique ((hi 0).congr_of_eventuallyEq (by
    filter_upwards [hev] with x hx
    simp [circlePoint, hx]))
  have h1 := (hw.mul_const (sin φ)).unique ((hi 1).congr_of_eventuallyEq (by
    filter_upwards [hev] with x hx
    simp [circlePoint, hx]))
  have hφ := sin_sq_add_cos_sq φ
  have : sin θ ^ 2 = 0 := by
    have e0 : sin θ * cos φ = 0 := by linarith
    have e1 : sin θ * sin φ = 0 := by linarith
    linear_combination (-sin θ ^ 2) * hφ + sin θ * sin φ * e1 + sin θ * cos φ * e0
  rw [hc] at hs
  nlinarith

/-- The circle with its outer arc turned by the angle `φ`. -/
def circleKnot (φ : ℝ) : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ => circlePoint φ) (fun _ => contDiff_circlePoint_apply φ)
    (fun _ => circlePoint_periodic φ) (fun _ => deriv_circlePoint_ne_zero φ)
    fun _ _ _ _ h => ⟨Subsingleton.elim _ _, circlePoint_injective h⟩

theorem circlePoint_angle_of_ge {t : ℝ} (h : 3 / 4 ≤ t) (θ : ℝ) :
    circlePoint (angle t) θ = circlePoint 0 θ := by
  rw [angle_of_ge h, circlePoint_two_pi]

/-- The loop that turns the outer arc of the circle once about the axis. -/
def circleLoop : Knot.Link.Isotopy (circleKnot 0) (circleKnot 0) where
  toFun t := circleKnot (angle t)
  contMDiff' _ := Knot.Link.contMDiff_prod_iff_contDiff.2
    (contDiff_circlePoint.comp ((contDiff_angle.comp contDiff_fst).prodMk contDiff_snd))
  start' := ⟨1 / 4, by norm_num, fun t ht => by rw [angle_of_le ht.le]⟩
  finish' := ⟨1 / 4, by norm_num, fun t ht => by
    rw [angle_of_ge (by linarith), angle_of_ge (by norm_num : (3 : ℝ) / 4 ≤ 1)]⟩
  isReparametrization' := ⟨1, fun _ => id, fun _ => ⟨contDiff_id, fun _ => by simp, fun _ => rfl,
    fun θ => circlePoint_angle_of_ge (by norm_num) θ⟩⟩

/-- The parameter at which the circle enters the ball, at the upper pole. -/
def circleEnd : ℝ := arccos (-(3 / 5))

theorem cos_circleEnd : cos circleEnd = -(3 / 5) := cos_arccos (by norm_num) (by norm_num)

theorem sin_circleEnd : sin circleEnd = 4 / 5 := by
  rw [circleEnd, sin_arccos, show (1 : ℝ) - (-(3 / 5)) ^ 2 = (4 / 5) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem half_pi_lt_circleEnd : π / 2 < circleEnd := by
  by_contra h
  have := cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [arccos_nonneg (-(3 / 5)), pi_pos, show circleEnd = arccos (-(3 / 5)) from rfl])
    (not_lt.1 h)
  rw [cos_circleEnd] at this
  norm_num at this

theorem circleEnd_lt_pi : circleEnd < π := by
  refine lt_of_le_of_ne (arccos_le_pi _) fun h => ?_
  have := cos_circleEnd
  rw [h, cos_pi] at this
  norm_num at this

theorem lt_cos_of_mem {θ : ℝ} (h : θ ∈ Ioo (-circleEnd) circleEnd) : -(3 / 5) < cos θ := by
  rw [← cos_circleEnd, ← cos_abs θ]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) circleEnd_lt_pi.le (abs_lt.2 h)

theorem cos_le_of_mem {θ : ℝ} (h : θ ∈ Icc circleEnd (-circleEnd + 2 * π)) :
    cos θ ≤ -(3 / 5) := by
  have h1 : |θ - π| ≤ π - circleEnd := abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  have h2 := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (θ - π))
    (by linarith [half_pi_lt_circleEnd, pi_pos] : π - circleEnd ≤ π) h1
  rw [cos_abs, cos_sub_pi, cos_pi_sub, cos_circleEnd] at h2
  linarith

/-- Away from the ends the turned points are those of a half plane through the axis. -/
theorem circlePoint_of_ge (φ : ℝ) {θ : ℝ} (h : -(1 / 4) ≤ cos θ) :
    circlePoint φ θ = !₂[(3 + 5 * cos θ) * cos φ, (3 + 5 * cos θ) * sin φ, 5 * sin θ] := by
  simp [circlePoint, hold_of_ge h]

/-- **Every direction off the axis is met** by the turning arc. -/
theorem exists_circle_ray {u : EuclideanSpace ℝ (Fin 3)} (hu : 0 < u 0 ^ 2 + u 1 ^ 2) :
    ∃ t ∈ Ico (1 / 4 : ℝ) (3 / 4), ∃ θ ∈ Ioo (-circleEnd) circleEnd, ∃ l : ℝ, 0 < l ∧
      circlePoint (angle t) θ = l • u := by
  have hA := half_pi_lt_circleEnd
  have hpi := pi_pos
  set ρ := √(u 0 ^ 2 + u 1 ^ 2) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 hu
  have hρ2 : ρ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt hu.le
  have circle : ∀ x y r : ℝ, 0 < r → x ^ 2 + y ^ 2 = r ^ 2 →
      ∃ t ∈ Ico (1 / 4 : ℝ) (3 / 4), r * cos (angle t) = x ∧ r * sin (angle t) = y := by
    intro x y r hr h
    obtain ⟨α, hα, hc, hs⟩ := exists_angle (x := x / r) (y := y / r) (by field_simp; linarith)
    obtain ⟨t, ⟨ht, hta⟩, -⟩ := existsUnique_angle hα
    exact ⟨t, ht, by rw [hta, hc]; field_simp, by rw [hta, hs]; field_simp⟩
  rcases le_or_gt (3 * |u 2|) (5 * ρ) with h | h
  · obtain ⟨θ, hθ, hF⟩ := intermediate_value_Icc (show -(π / 2) ≤ π / 2 by linarith)
      (show ContinuousOn (fun x => 5 * sin x * ρ - u 2 * (3 + 5 * cos x)) (Icc _ _) by fun_prop)
      (show (0 : ℝ) ∈ Icc _ _ by
        simp only [sin_neg, sin_pi_div_two, cos_neg, cos_pi_div_two, mul_zero, add_zero, mem_Icc]
        constructor <;> linarith [neg_abs_le (u 2), le_abs_self (u 2)])
    have hc : 0 ≤ cos θ := cos_nonneg_of_mem_Icc hθ
    obtain ⟨t, ht, h0, h1⟩ := circle (u 0) (u 1) ρ hρ hρ2.symm
    have hw : 0 < 3 + 5 * cos θ := by linarith
    refine ⟨t, ht, θ, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, (3 + 5 * cos θ) / ρ,
      div_pos hw hρ, ?_⟩
    rw [circlePoint_of_ge _ (by linarith)]
    simp only at hF
    ext i
    fin_cases i
    · simp [← h0]
      field_simp
    · simp [← h1]
      field_simp
    · simp
      field_simp
      linarith
  · have h2 : 0 < |u 2| := by nlinarith
    obtain ⟨s, hs, hsu⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ u 2 = s * |u 2| := by
      rcases le_total 0 (u 2) with h | h
      · exact ⟨1, .inl rfl, by rw [abs_of_nonneg h, one_mul]⟩
      · exact ⟨-1, .inr rfl, by rw [abs_of_nonpos h]; ring⟩
    let w : ℝ → ℝ := fun τ => 3 + 5 * cos τ
    let l : ℝ → ℝ := fun τ => 5 * sin τ / |u 2|
    have hcont : Continuous fun τ =>
        √((l τ * u 0 - w τ * (1 - hold τ)) ^ 2 + (l τ * u 1) ^ 2) - w τ * hold τ := by
      have := contDiff_hold.continuous
      fun_prop
    have hhalf : hold (π / 2) = 1 := hold_of_ge (by rw [cos_pi_div_two]; norm_num)
    have hsq : ∀ x : ℝ, 0 ≤ x → √((x * u 0) ^ 2 + (x * u 1) ^ 2) = x * ρ := fun x hx => by
      rw [show (x * u 0) ^ 2 + (x * u 1) ^ 2 = (x * ρ) ^ 2 by rw [mul_pow x ρ, hρ2]; ring]
      exact Real.sqrt_sq (mul_nonneg hx hρ.le)
    have hlast : 0 < √((l circleEnd * u 0 - w circleEnd * (1 - hold circleEnd)) ^ 2 +
        (l circleEnd * u 1) ^ 2) - w circleEnd * hold circleEnd := by
      have e : w circleEnd = 0 := by simp only [w, cos_circleEnd]; norm_num
      have el : 0 < l circleEnd := by simp only [l, sin_circleEnd]; positivity
      rw [e, zero_mul, zero_mul, sub_zero, sub_zero, hsq _ el.le]
      positivity
    obtain ⟨τ, hτ, hD⟩ := intermediate_value_Icc hA.le hcont.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ by
        refine ⟨?_, hlast.le⟩
        simp only [hhalf, sub_self, mul_zero, sub_zero, mul_one]
        rw [hsq _ (by simp only [l, sin_pi_div_two]; positivity)]
        simp only [l, w, sin_pi_div_two, cos_pi_div_two]
        have : 5 * 1 / |u 2| * ρ ≤ 3 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ h2]
          linarith
        linarith)
    have hτA : τ < circleEnd := lt_of_le_of_ne hτ.2 fun e => by
      simp only at hD
      rw [e] at hD
      exact hlast.ne' hD
    have hsin : 0 < sin τ := sin_pos_of_pos_of_lt_pi (by linarith [hτ.1])
      (hτA.trans circleEnd_lt_pi)
    have hl : 0 < l τ := by simp only [l]; positivity
    have hmem : s * τ ∈ Ioo (-circleEnd) circleEnd := by
      rcases hs with rfl | rfl <;> constructor <;> linarith [hτ.1]
    have hw : 0 < w τ := by
      have := lt_cos_of_mem (θ := τ) ⟨by linarith [hτ.1], hτA⟩
      simp only [w]
      linarith
    have hcos : cos (s * τ) = cos τ := by rcases hs with rfl | rfl <;> simp
    have hsins : sin (s * τ) = s * sin τ := by rcases hs with rfl | rfl <;> simp
    have hold' : hold (s * τ) = hold τ := by rw [hold, hold, hcos]
    have hsq' : (l τ * u 0 - w τ * (1 - hold τ)) ^ 2 + (l τ * u 1) ^ 2 = (w τ * hold τ) ^ 2 := by
      simp only at hD
      rw [← sub_eq_zero.1 hD, Real.sq_sqrt (by positivity)]
    obtain ⟨t, ht, h0, h1⟩ : ∃ t ∈ Ico (1 / 4 : ℝ) (3 / 4),
        w τ * hold τ * cos (angle t) = l τ * u 0 - w τ * (1 - hold τ) ∧
          w τ * hold τ * sin (angle t) = l τ * u 1 := by
      rcases (mul_nonneg hw.le (hold_nonneg τ)).eq_or_lt with h0 | h0
      · rw [← h0, zero_pow two_ne_zero] at hsq'
        have hy : l τ * u 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
          (hsq' ▸ le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _))
        have hx : l τ * u 0 - w τ * (1 - hold τ) = 0 := pow_eq_zero_iff two_ne_zero |>.1
          (le_antisymm (hsq' ▸ le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
        exact ⟨1 / 4, ⟨le_rfl, by norm_num⟩, by rw [← h0, zero_mul, hx], by rw [← h0, zero_mul, hy]⟩
      · exact circle _ _ _ h0 hsq'
    refine ⟨t, ht, s * τ, hmem, l τ, hl, ?_⟩
    ext i
    fin_cases i
    · simp [circlePoint, hcos, hold']
      simp only [w] at h0
      linarith
    · simp [circlePoint, hcos, hold']
      simp only [w] at h1
      linarith
    · simp [circlePoint, hsins]
      rw [hsu]
      simp only [l]
      field_simp

/-- The slope of the outer arc, seen from the centre, rises strictly. -/
theorem strictMonoOn_circleSlope :
    StrictMonoOn (fun θ => sin θ / (3 + 5 * cos θ)) (Ioo (-circleEnd) circleEnd) := by
  have hw : ∀ θ ∈ Ioo (-circleEnd) circleEnd, 0 < 3 + 5 * cos θ := fun θ hθ => by
    linarith [lt_cos_of_mem hθ]
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (continuous_sin.continuousOn.div (by fun_prop) fun θ hθ => (hw θ hθ).ne') fun θ hθ => ?_
  rw [interior_Ioo] at hθ
  have hd := (hasDerivAt_sin θ).div (((hasDerivAt_cos θ).const_mul 5).const_add 3) (hw θ hθ).ne'
  have e : deriv (fun θ => sin θ / (3 + 5 * cos θ)) θ = _ := hd.deriv
  rw [e]
  refine div_pos ?_ (pow_pos (hw θ hθ) 2)
  nlinarith [sin_sq_add_cos_sq θ, lt_cos_of_mem hθ]

/-- **A direction near the equator is met once** by the turning arc. -/
theorem circle_ray_unique {u : EuclideanSpace ℝ (Fin 3)} (hu : |u 2| < u 1) {t t' θ θ' l l' : ℝ}
    (hθ : θ ∈ Ioo (-circleEnd) circleEnd) (hθ' : θ' ∈ Ioo (-circleEnd) circleEnd)
    (hl : 0 < l) (hl' : 0 < l') (e : circlePoint (angle t) θ = l • u)
    (e' : circlePoint (angle t') θ' = l' • u) : t = t' ∧ θ = θ' := by
  have hu1 : 0 < u 1 := (abs_nonneg _).trans_lt hu
  set ρ := √(u 0 ^ 2 + u 1 ^ 2) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ2 : ρ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := Real.sq_sqrt (by positivity)
  have key : ∀ {t θ l : ℝ}, θ ∈ Ioo (-circleEnd) circleEnd → 0 < l →
      circlePoint (angle t) θ = l • u → 3 + 5 * cos θ = l * ρ ∧ 5 * sin θ = l * u 2 ∧
        ρ * cos (angle t) = u 0 ∧ ρ * sin (angle t) = u 1 := by
    intro t θ l hθ hl e
    have hw : 0 < 3 + 5 * cos θ := by linarith [lt_cos_of_mem hθ]
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    simp only [circlePoint, PiLp.toLp_apply, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul] at h2
    have hc : -(1 / 4) ≤ cos θ := by
      by_contra hc
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
      simp only [circlePoint, PiLp.toLp_apply, Matrix.cons_val, PiLp.smul_apply, smul_eq_mul] at h1
      have h3 : hold θ * sin (angle t) ≤ 1 := by
        nlinarith [hold_nonneg θ, hold_le_one θ, sin_le_one (angle t),
          mul_nonneg (hold_nonneg θ) (sub_nonneg.2 (sin_le_one (angle t)))]
      have h4 : l * u 1 ≤ 7 / 4 := by
        rw [← h1]
        nlinarith [mul_le_mul_of_nonneg_left h3 hw.le]
      have h5 : |5 * sin θ| < 7 / 4 := by
        rw [h2, abs_mul, abs_of_pos hl]
        nlinarith [mul_lt_mul_of_pos_left hu hl]
      have h6 := abs_lt.1 h5
      nlinarith [sin_sq_add_cos_sq θ, lt_cos_of_mem hθ]
    rw [circlePoint_of_ge _ hc] at e
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    simp only [Matrix.cons_val, PiLp.smul_apply, smul_eq_mul] at h0 h1
    have hwl : 3 + 5 * cos θ = l * ρ := by
      refine (pow_left_inj₀ hw.le (mul_pos hl hρ).le two_ne_zero).1 ?_
      rw [mul_pow, hρ2]
      linear_combination ((3 + 5 * cos θ) * cos (angle t) + l * u 0) * h0 +
        ((3 + 5 * cos θ) * sin (angle t) + l * u 1) * h1 -
        (3 + 5 * cos θ) ^ 2 * sin_sq_add_cos_sq (angle t)
    rw [hwl] at h0 h1
    exact ⟨hwl, h2, mul_left_cancel₀ hl.ne' (by linarith), mul_left_cancel₀ hl.ne' (by linarith)⟩
  obtain ⟨a1, a2, a3, a4⟩ := key hθ hl e
  obtain ⟨b1, b2, b3, b4⟩ := key hθ' hl' e'
  have mem : ∀ {t : ℝ}, ρ * sin (angle t) = u 1 → t ∈ Ico (1 / 4 : ℝ) (3 / 4) := by
    intro t h
    constructor
    · by_contra ht
      rw [angle_of_le (not_le.1 ht).le, sin_zero] at h
      linarith
    · by_contra ht
      rw [angle_of_ge (not_lt.1 ht), sin_two_pi] at h
      linarith
  have hang : ∀ {t : ℝ}, t ∈ Ico (1 / 4 : ℝ) (3 / 4) → angle t ∈ Ico 0 (2 * π) := fun {t} ht => by
    refine ⟨mul_nonneg (by positivity) (smoothTransition.nonneg _), ?_⟩
    have := smoothTransition_strictMonoOn
      (show 2 * t - 1 / 2 ∈ Icc (0 : ℝ) 1 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩) (by linarith [ht.2])
    rw [smoothTransition.one_of_one_le le_rfl] at this
    rw [angle]
    exact mul_lt_of_lt_one_right (by positivity) this
  have ht := mem a4
  have ht' := mem b4
  refine ⟨(existsUnique_angle (hang ht')).unique ⟨ht, ?_⟩ ⟨ht', rfl⟩,
    strictMonoOn_circleSlope.injOn hθ hθ' ?_⟩
  · exact eq_of_cos_sin (hang ht) (hang ht') (mul_left_cancel₀ hρ.ne' (a3.trans b3.symm))
      (mul_left_cancel₀ hρ.ne' (a4.trans b4.symm))
  · rw [a1, b1, div_eq_div_iff (mul_pos hl hρ).ne' (mul_pos hl' hρ).ne']
    linear_combination l' * ρ / 5 * a2 - l * ρ / 5 * b2

end FoamCat.SweepAround.Witnesses

end
