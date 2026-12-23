/-
A push of the half plane off its boundary line.
-/
import Canon.Lemmas.Analysis.HalfPolar
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A push off the boundary line of a half plane

Around a centre on the boundary line of the half plane the points are moved along circles away from
the line, inside the unit disc.  The push is a smooth embedding off its centre.  There are two
versions.  One moves also the points near the centre, all by the same part of the angle, so that it
commutes there with positive multiples; it moves every ray off the boundary.  The other one does not
move the points near its centre, which is different from the origin, but it moves the origin.

## Main definitions and results

* `Published2.Links.MarkedSurface.planePush`: the push.
* `Published2.Links.MarkedSurface.planePull_planePush`: it has a smooth left inverse.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Published2.Links.MarkedSurface

/-- How strongly the push moves points, as a function of the distance from its centre. -/
def pushCutoff (b : Bool) (r : ℝ) : ℝ :=
  smoothTransition (2 - 2 * r) * bif b then 1 else smoothTransition (4 * r - 1)

/-- The part of the way to the middle ray by which a point is moved at the time `x.1` and the
distance `x.2` from the centre. -/
def pushAmount (b : Bool) (x : ℝ × ℝ) : ℝ := smoothTransition x.1 / 2 * pushCutoff b x.2

/-- The centre of the push. -/
def pushCentre (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  bif b then 0 else EuclideanSpace.single 1 (1 / 2)

/-- The **push of the half plane** off its boundary line, at the time `u`. -/
def planePush (b : Bool) (u : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pushCentre b + HalfPolar.twist 0 (fun r => pushAmount b (u, r)) (v - pushCentre b)

/-- A left inverse of the push. -/
def planePull (b : Bool) (u : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pushCentre b + HalfPolar.untwist 0 (fun r => pushAmount b (u, r)) (v - pushCentre b)

variable {b : Bool} {u r : ℝ} {v : EuclideanSpace ℝ (Fin 2)}

/-- The cutoff is smooth. -/
theorem contDiff_pushCutoff (b : Bool) : ContDiff ℝ ∞ (pushCutoff b) := by
  have h : ContDiff ℝ ∞ fun r : ℝ => smoothTransition (2 - 2 * r) :=
    smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))
  cases b
  · exact h.mul (smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const))
  · exact h.mul contDiff_const

/-- The part of the way depends smoothly on the time and the distance. -/
theorem contDiff_pushAmount (b : Bool) : ContDiff ℝ ∞ (pushAmount b) :=
  ((smoothTransition.contDiff.comp contDiff_fst).div_const 2).mul
    ((contDiff_pushCutoff b).comp contDiff_snd)

/-- The cutoff takes values between zero and one. -/
theorem pushCutoff_mem (b : Bool) (r : ℝ) : pushCutoff b r ∈ Icc (0 : ℝ) 1 := by
  have h1 := smoothTransition.nonneg (2 - 2 * r)
  have h2 := smoothTransition.le_one (2 - 2 * r)
  cases b
  · have h3 := smoothTransition.nonneg (4 * r - 1)
    have h4 := smoothTransition.le_one (4 * r - 1)
    exact ⟨mul_nonneg h1 h3, mul_le_one₀ h2 h3 h4⟩
  · simpa [pushCutoff] using And.intro h1 h2

/-- Points are moved at most half of the way to the middle ray. -/
theorem pushAmount_mem (b : Bool) (x : ℝ × ℝ) : pushAmount b x ∈ Icc (0 : ℝ) (1 / 2) := by
  have h1 := smoothTransition.nonneg x.1
  have h2 := smoothTransition.le_one x.1
  have h3 := pushCutoff_mem b x.2
  constructor <;> simp only [pushAmount] <;> nlinarith [h3.1, h3.2]

/-- Points at distance at least one are not moved. -/
theorem pushCutoff_of_one_le (h : 1 ≤ r) : pushCutoff b r = 0 := by
  rw [pushCutoff, smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- The cutoff is constant near the centre. -/
theorem pushCutoff_of_le (h : r ≤ 1 / 4) : pushCutoff b r = bif b then 1 else 0 := by
  rw [pushCutoff, smoothTransition.one_of_one_le (by linarith), one_mul]
  cases b
  · exact smoothTransition.zero_of_nonpos (by linarith)
  · rfl

/-- Around the origin the points are moved. -/
theorem pushCutoff_norm_pushCentre (b : Bool) : 0 < pushCutoff b ‖(0 : EuclideanSpace ℝ (Fin 2)) -
    pushCentre b‖ := by
  cases b
  · have h : ‖(0 : EuclideanSpace ℝ (Fin 2)) - pushCentre false‖ = 1 / 2 := by
      rw [zero_sub, norm_neg]
      simp [pushCentre]
    rw [h, pushCutoff]
    exact mul_pos (smoothTransition.pos_of_pos (by norm_num))
      (smoothTransition.pos_of_pos (by norm_num))
  · simp [pushCentre, pushCutoff]
    exact smoothTransition.pos_of_pos (by norm_num)

/-- The centre lies on the boundary line. -/
theorem pushCentre_apply_zero (b : Bool) : pushCentre b 0 = 0 := by
  cases b <;> simp [pushCentre]

/-- The origin is not moved by a twist around it. -/
theorem twist_zero (a : ℝ → ℝ) : HalfPolar.twist 0 a 0 = 0 := by
  ext i
  fin_cases i <;> simp [HalfPolar.twist, HalfPolar.point]

/-- The push does not move its centre. -/
@[simp]
theorem planePush_pushCentre : planePush b u (pushCentre b) = pushCentre b := by
  rw [planePush, sub_self, twist_zero, add_zero]

/-- The centre is the only point of the half plane off the domain of the angles at the centre. -/
theorem sub_pushCentre_mem (h : 0 ≤ v 0) (hv : v ≠ pushCentre b) :
    v - pushCentre b ∈ HalfPolar.domain :=
  HalfPolar.mem_domain (by rw [PiLp.sub_apply, pushCentre_apply_zero, sub_zero]; exact h)
    (sub_ne_zero.2 hv)

/-- Points at which the cutoff vanishes are not moved. -/
theorem planePush_of_cutoff (h : 0 ≤ v 0) (hc : pushCutoff b ‖v - pushCentre b‖ = 0) :
    planePush b u v = v := by
  rcases eq_or_ne v (pushCentre b) with rfl | hv
  · exact planePush_pushCentre
  · rw [planePush, HalfPolar.twist_of_eq_zero (sub_pushCentre_mem h hv)
      (by rw [pushAmount, hc, mul_zero]), add_sub_cancel]

/-- At time zero the push is the identity. -/
theorem planePush_time_zero (h : 0 ≤ v 0) : planePush b 0 v = v := by
  rcases eq_or_ne v (pushCentre b) with rfl | hv
  · exact planePush_pushCentre
  · rw [planePush, HalfPolar.twist_of_eq_zero (sub_pushCentre_mem h hv)
      (by simp [pushAmount]), add_sub_cancel]

/-- The push preserves the distance from the centre. -/
theorem norm_planePush_sub : ‖planePush b u v - pushCentre b‖ = ‖v - pushCentre b‖ := by
  rw [planePush, add_sub_cancel_left, HalfPolar.norm_twist]

/-- The push maps the half plane into itself. -/
theorem planePush_apply_zero_nonneg (h : 0 ≤ v 0) : 0 ≤ planePush b u v 0 := by
  have h1 := pushAmount_mem b (u, ‖v - pushCentre b‖)
  rw [planePush, PiLp.add_apply, pushCentre_apply_zero, zero_add]
  exact HalfPolar.twist_apply_zero_nonneg
    (by rw [PiLp.sub_apply, pushCentre_apply_zero, sub_zero]; exact h) (by simp)
    ⟨h1.1, h1.2.trans (by norm_num)⟩

/-- Points off the boundary line stay off it. -/
theorem planePush_apply_zero_pos_of_pos (h : 0 < v 0) : 0 < planePush b u v 0 := by
  have h1 := pushAmount_mem b (u, ‖v - pushCentre b‖)
  rw [planePush, PiLp.add_apply, pushCentre_apply_zero, zero_add]
  exact HalfPolar.twist_apply_zero_pos_of_pos
    (by rw [PiLp.sub_apply, pushCentre_apply_zero, sub_zero]; exact h) (by simp)
    ⟨h1.1, h1.2.trans (by norm_num)⟩

/-- The points near the centre leave the boundary line. -/
theorem planePush_apply_zero_pos (h : 0 ≤ v 0) (hv : v ≠ pushCentre b) (hu : 0 < u)
    (hc : 0 < pushCutoff b ‖v - pushCentre b‖) : 0 < planePush b u v 0 := by
  have h1 := pushAmount_mem b (u, ‖v - pushCentre b‖)
  rw [planePush, PiLp.add_apply, pushCentre_apply_zero, zero_add]
  exact HalfPolar.twist_apply_zero_pos (sub_pushCentre_mem h hv)
    (by rw [PiLp.sub_apply, pushCentre_apply_zero, sub_zero]; exact h) (by simp)
    ⟨mul_pos (half_pos (smoothTransition.pos_of_pos hu)) hc, h1.2.trans (by norm_num)⟩

/-- The push moves no point of the unit disc around the centre far away from the origin. -/
theorem abs_planePush_apply_le (h : ‖v - pushCentre b‖ ≤ 1) (i : Fin 2) :
    |planePush b u v i| ≤ 2 := by
  have h1 : |(planePush b u v - pushCentre b) i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ i).trans (norm_planePush_sub.trans_le h)
  have h2 : |pushCentre b i| ≤ 1 := by
    cases b <;> fin_cases i <;> norm_num [pushCentre, abs_le]
  rw [PiLp.sub_apply] at h1
  have := abs_sub_abs_le_abs_sub (planePush b u v i) (pushCentre b i)
  linarith

/-- The push has a left inverse off its centre. -/
theorem planePull_planePush (h : 0 ≤ v 0) (hv : v ≠ pushCentre b) :
    planePull b u (planePush b u v) = v := by
  have h1 := (pushAmount_mem b (u, ‖v - pushCentre b‖)).2
  rw [planePull, planePush, add_sub_cancel_left,
    HalfPolar.untwist_twist (sub_pushCentre_mem h hv) (by linarith), add_sub_cancel]

/-- Off the centre the pushed points have an angle at the centre. -/
theorem planePush_sub_mem (h : 0 ≤ v 0) (hv : v ≠ pushCentre b) :
    planePush b u v - pushCentre b ∈ HalfPolar.domain := by
  rw [planePush, add_sub_cancel_left]
  exact HalfPolar.twist_mem_domain (sub_pushCentre_mem h hv)

/-- The push is injective on the half plane. -/
theorem injOn_planePush : InjOn (planePush b u) {v | 0 ≤ v 0} := fun v hv w hw e => by
  rcases eq_or_ne v (pushCentre b) with rfl | hv'
  · have h := norm_planePush_sub (b := b) (u := u) (v := w)
    rw [← e, norm_planePush_sub, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h
    exact h.symm
  · rcases eq_or_ne w (pushCentre b) with rfl | hw'
    · have h := norm_planePush_sub (b := b) (u := u) (v := v)
      rw [e, norm_planePush_sub, sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at h
      exact h
    · rw [← planePull_planePush (u := u) hv hv', e, planePull_planePush hw hw']

/-- The push is smooth off its centre. -/
theorem contDiffOn_planePush : ContDiffOn ℝ ∞
    (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planePush b p.1 p.2)
    {p | p.2 - pushCentre b ∈ HalfPolar.domain} :=
  contDiffOn_const.add (ContDiffOn.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      (p.1, p.2 - pushCentre b))
    (HalfPolar.contDiffOn_twist (P := ℝ) (σ := 0) (contDiff_pushAmount b))
    (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn fun _ hp => ⟨trivial, hp⟩)

/-- The left inverse of the push is smooth off the centre. -/
theorem contDiffOn_planePull :
    ContDiffOn ℝ ∞ (planePull b u) {v | v - pushCentre b ∈ HalfPolar.domain} := by
  refine contDiffOn_const.add (ContDiffOn.comp (f := fun v => v - pushCentre b)
    (HalfPolar.contDiffOn_untwist (σ := 0)
      ((contDiff_pushAmount b).comp (contDiff_const.prodMk contDiff_id)) fun r => ?_)
    (contDiff_id.sub contDiff_const).contDiffOn fun v hv => hv)
  have := (pushAmount_mem b (u, r)).2
  show pushAmount b (u, r) ≠ 1
  linarith

/-- The rays at a marked centre, moved by the push. -/
def rayPush (u : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  HalfPolar.twist 0 (fun _ => smoothTransition u / 2) v

/-- Near a marked centre the push commutes with positive multiples. -/
theorem planePush_smul (hr : 0 ≤ r) (h : ‖r • v‖ ≤ 1 / 4) :
    planePush true u (r • v) = r • rayPush u v := by
  have h0 : pushCentre true = 0 := rfl
  rw [planePush, h0, sub_zero, zero_add]
  rcases hr.eq_or_lt with rfl | hr
  · rw [zero_smul, zero_smul, twist_zero]
  · exact HalfPolar.twist_smul hr (by
      rw [pushAmount, pushCutoff_of_le h, cond_true, mul_one])

/-- The part of the way by which the rays are moved. -/
theorem smoothTransition_half_mem (u : ℝ) : smoothTransition u / 2 ∈ Icc (0 : ℝ) (1 / 2) := by
  have h1 := smoothTransition.nonneg u
  have h2 := smoothTransition.le_one u
  constructor <;> linarith

/-- A pushed ray is not the zero vector. -/
theorem rayPush_ne_zero (h : v ∈ HalfPolar.domain) : rayPush u v ≠ 0 :=
  HalfPolar.ne_zero (HalfPolar.twist_mem_domain h)

/-- Different rays are moved to different rays. -/
theorem eq_smul_of_rayPush_eq_smul {w : EuclideanSpace ℝ (Fin 2)} (hv : v ∈ HalfPolar.domain)
    (hw : w ∈ HalfPolar.domain) (hr : 0 < r) (h : rayPush u v = r • rayPush u w) : v = r • w := by
  have h1 : rayPush u v = rayPush u (r • w) :=
    h.trans (HalfPolar.twist_smul (a := fun _ => smoothTransition u / 2) hr rfl).symm
  have h2 : smoothTransition u / 2 ≠ 1 := by linarith [(smoothTransition_half_mem u).2]
  have h3 := congrArg (HalfPolar.untwist 0 fun _ => smoothTransition u / 2) h1
  rwa [rayPush, rayPush, HalfPolar.untwist_twist hv h2,
    HalfPolar.untwist_twist (HalfPolar.smul_mem_domain hr hw) h2] at h3

/-- At positive times every ray is moved off the boundary line. -/
theorem rayPush_apply_zero_pos (hv : v ∈ HalfPolar.domain) (h : 0 ≤ v 0) (hu : 0 < u) :
    0 < rayPush u v 0 :=
  HalfPolar.twist_apply_zero_pos hv h (by simp) ⟨half_pos (smoothTransition.pos_of_pos hu),
    (smoothTransition_half_mem u).2.trans (by norm_num)⟩

/-- Rays off the boundary line stay off it. -/
theorem rayPush_apply_zero_pos_of_pos (h : 0 < v 0) : 0 < rayPush u v 0 :=
  HalfPolar.twist_apply_zero_pos_of_pos h (by simp) ⟨(smoothTransition_half_mem u).1,
    (smoothTransition_half_mem u).2.trans (by norm_num)⟩

end Published2.Links.MarkedSurface
