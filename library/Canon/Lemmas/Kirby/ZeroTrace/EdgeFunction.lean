/-
The rounded region without a thin handle, seen from the centre of the ball.
-/
import Canon.Lemmas.Analysis.TransversalRoot
import Canon.Lemmas.Kirby.DualHandles.Handle
import Canon.Lemmas.Kirby.ZeroTrace.HandleRounding

/-!
# The edge of the rounded region

In the coordinates `(a, b)` of a handle the ball is `1 ≤ ‖a‖`, and the point `(a, b)` lies on the
ray from the centre `‖a‖ = 2`, `b = 0` of the ball in the direction `β`, at the distance `s`, where
`‖a‖ = 2 - s` and `b = s β`.  Take from the rounded region a thin handle, the set of the points
with `‖a‖ < 3/4` and `1 - bump (2 ‖a‖ / 3) < ‖b‖²`.  What remains is met by each ray in the interval
up to `s = edge β`, where `edge` is a smooth function, which is `1` outside the disc of radius
`101/100`.

## Main definitions

* `Kirby.HandleRounding.ballSide`: the rounded region without the thin handle.
* `Kirby.HandleRounding.edge`: the length of the ray in it.

## Main results

* `Kirby.HandleRounding.contDiff_edge`, `Kirby.HandleRounding.mem_ballSide_iff`.
* `Kirby.HandleRounding.edge_eq_one`, `Kirby.HandleRounding.lt_edge`.
-/

open Set Metric Filter CornerRounding
open Kirby.DualHandles (bump)
open scoped ContDiff Topology

noncomputable section

namespace Kirby.HandleRounding

/-! ### The slope of the profile -/

/-- Away from zero the slope of the profile is that of the absolute value. -/
theorem hasDerivAt_profile_of_pos {u : ℝ} (h : 3 / 2000 < u) : HasDerivAt profile 1 u := by
  refine (hasDerivAt_id u).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds h] with v hv
  have h0 : 0 < v := lt_trans (by norm_num) hv
  rw [profile_eq_abs (by rw [abs_of_pos h0]; exact le_of_lt hv), abs_of_pos h0, id]

/-- Away from zero the slope of the profile is that of the absolute value. -/
theorem hasDerivAt_profile_of_neg {u : ℝ} (h : u < -(3 / 2000)) : HasDerivAt profile (-1) u := by
  refine (hasDerivAt_id u).neg.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds h] with v hv
  have h0 : v < 0 := lt_trans hv (by norm_num)
  rw [profile_eq_abs (by rw [abs_of_neg h0]; exact le_neg_of_le_neg (le_of_lt hv)),
    abs_of_neg h0]
  rfl

/-- The slope of the profile is at most ten. -/
theorem abs_deriv_profile_le (u : ℝ) : |deriv profile u| ≤ 10 := by
  rcases lt_or_ge (3 / 2000) |u| with h | h
  · rcases lt_abs.1 h with h | h
    · rw [(hasDerivAt_profile_of_pos h).deriv]
      norm_num
    · rw [(hasDerivAt_profile_of_neg (lt_neg_of_lt_neg h)).deriv]
      norm_num
  rcases eq_or_ne u 0 with rfl | hu
  · have h0 : profile =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (ε := 1 / 1000) (by norm_num)] with v hv
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hv
      rw [profile, horWindow, window_eq_one (by rw [abs_mul, abs_of_pos (by norm_num)]; linarith),
        sub_self, zero_mul]
    rw [h0.deriv_eq, deriv_const, abs_zero]
    norm_num
  · have hw : HasDerivAt horWindow (deriv window (1000 * u) * 1000) u := by
      have h1 : HasDerivAt (fun x : ℝ => 1000 * x) 1000 u := by
        simpa using (hasDerivAt_id u).const_mul (1000 : ℝ)
      exact (hasDerivAt_window (1000 * u)).differentiableAt.hasDerivAt.comp u h1
    have hp : HasDerivAt profile (-(deriv window (1000 * u) * 1000) * |u| +
        (1 - horWindow u) * SignType.sign u) u :=
      (hw.const_sub 1).mul (hasDerivAt_abs hu)
    rw [hp.deriv]
    have h1 : |(-(deriv window (1000 * u) * 1000) * |u|)| ≤ 6 * 1000 * (3 / 2000) := by
      rw [abs_mul, abs_neg, abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (abs_deriv_window_le _) (by norm_num)) h
        (abs_nonneg u) (by norm_num)
    have h2 : |(1 - horWindow u) * SignType.sign u| ≤ 1 := by
      rw [abs_mul]
      refine mul_le_one₀ ?_ (abs_nonneg _) ?_
      · have h3 : 0 ≤ 1 - horWindow u := sub_nonneg.2 (window_le_one _)
        rw [abs_of_nonneg h3]
        exact sub_le_self 1 (window_nonneg _)
      · rcases hu.lt_or_gt with h | h <;> simp [h]
    exact (abs_add_le _ _).trans (by linarith)

/-- The profile is nonnegative. -/
theorem profile_nonneg (u : ℝ) : 0 ≤ profile u :=
  mul_nonneg (sub_nonneg.2 (window_le_one _)) (abs_nonneg u)

/-- The bump decreases before `1/2`. -/
theorem deriv_bump_neg {r : ℝ} (h : r < 1 / 2) : deriv bump r < 0 := by
  have h0 : 0 < 1 / 2 - r := sub_pos.2 h
  have he : HasDerivAt (fun r : ℝ => Real.exp (4 - (1 / 2 - r)⁻¹))
      (Real.exp (4 - (1 / 2 - r)⁻¹) * -(1 / (1 / 2 - r) ^ 2)) r := by
    have h := ((((hasDerivAt_id' r).const_sub (1 / 2 : ℝ)).inv h0.ne').const_sub (4 : ℝ)).exp
    convert! h using 1
    simp [one_div]
  have hd : bump =ᶠ[𝓝 r] fun r : ℝ => Real.exp (4 - (1 / 2 - r)⁻¹) := by
    filter_upwards [Iio_mem_nhds h] with r hr using DualHandles.bump_eq_exp hr
  rw [hd.deriv_eq, he.deriv]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_neg_of_pos (by positivity))

/-! ### The equation of the edge -/

/-- The equation of the edge at the distance `s` in the direction `β`. -/
def edgeEq (p : ℂ × ℝ) : ℝ :=
  bump ((4 - 2 * p.2) / 3) -
    (2 - p.2 * (1 + ‖p.1‖) + profile (p.2 * (‖p.1‖ - 1))) * (1 + p.2 * ‖p.1‖) / 2

/-- In directions of small norm the equation is polynomial up to the bump. -/
theorem edgeEq_of_le {p : ℂ × ℝ} (h : p.2 * (‖p.1‖ - 1) ≤ -(3 / 2000)) :
    edgeEq p = bump ((4 - 2 * p.2) / 3) + (p.2 * ‖p.1‖) ^ 2 - 1 := by
  have h0 : p.2 * (‖p.1‖ - 1) < 0 := h.trans_lt (by norm_num)
  rw [edgeEq, profile_eq_abs (by rw [abs_of_neg h0]; exact le_neg_of_le_neg h), abs_of_neg h0]
  ring

/-- The equation is smooth beyond the distance `1/2`. -/
theorem contDiffAt_edgeEq {p : ℂ × ℝ} (h : 1 / 2 < p.2) : ContDiffAt ℝ ∞ edgeEq p := by
  have hb : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => bump ((4 - 2 * p.2) / 3)) p :=
    DualHandles.contDiff_bump.contDiffAt.comp p
      ((contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_snd)).div_const 3)
  rcases lt_or_ge ‖p.1‖ (99 / 100) with hp | hp
  · have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => p.2 ^ 2 * ‖p.1‖ ^ 2) p :=
      (contDiffAt_snd.pow 2).mul (contDiffAt_fst.norm_sq ℝ)
    refine ((hb.add hn).sub (contDiffAt_const (c := (1 : ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_fst.norm continuous_const)).mem_nhds ⟨h, hp⟩] with q hq
    have h1 : 1 / 2 < q.2 := hq.1
    have h2 : ‖q.1‖ < 99 / 100 := hq.2
    rw [edgeEq_of_le (by nlinarith), mul_pow]
  · have hn : ContDiffAt ℝ ∞ (fun p : ℂ × ℝ => ‖p.1‖) p :=
      contDiffAt_fst.norm ℝ (norm_pos_iff.1 (by linarith))
    exact hb.sub ((((contDiffAt_const.sub (contDiffAt_snd.mul (contDiffAt_const.add hn))).add
      (contDiff_profile.contDiffAt.comp p (contDiffAt_snd.mul (hn.sub contDiffAt_const)))).mul
        (contDiffAt_const.add (contDiffAt_snd.mul hn))).div_const 2)

/-- The equation increases along the rays at its zeros. -/
theorem fderiv_edgeEq_pos {β : ℂ} {s : ℝ} (hs : s ∈ Icc (3 / 4 : ℝ) (7 / 4))
    (h0 : edgeEq (β, s) = 0) : 0 < fderiv ℝ edgeEq (β, s) (0, 1) := by
  obtain ⟨hs1, hs2⟩ := hs
  have hline : HasDerivAt (fun t => edgeEq (β, t)) (fderiv ℝ edgeEq (β, s) (0, 1)) s :=
    ((contDiffAt_edgeEq (show 1 / 2 < (β, s).2 by
      show 1 / 2 < s
      linarith)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_const s β).prodMk (hasDerivAt_id s))
  have hb : HasDerivAt (fun t : ℝ => bump ((4 - 2 * t) / 3))
      (deriv bump ((4 - 2 * s) / 3) * (-2 / 3)) s := by
    have h1 : HasDerivAt (fun t : ℝ => (4 - 2 * t) / 3) (-2 / 3) s := by
      simpa using (((hasDerivAt_id s).const_mul 2).const_sub 4).div_const 3
    exact ((DualHandles.contDiff_bump.differentiable (by simp)) _).hasDerivAt.comp s h1
  have hb0 : 0 ≤ deriv bump ((4 - 2 * s) / 3) * (-2 / 3) :=
    mul_nonneg_of_nonpos_of_nonpos DualHandles.antitone_bump.deriv_nonpos (by norm_num)
  set y := ‖β‖ with hy
  have hy0 : 0 ≤ y := norm_nonneg β
  rcases le_or_gt y (99 / 100) with h | h
  · have hle : ∀ᶠ t in 𝓝 s, edgeEq (β, t) = bump ((4 - 2 * t) / 3) + (t * y) ^ 2 - 1 := by
      filter_upwards [Ioi_mem_nhds (show 1 / 2 < s by linarith)] with t ht
      have ht' : 1 / 2 < t := ht
      exact edgeEq_of_le (p := (β, t)) (by
        show t * (y - 1) ≤ _
        nlinarith)
    have hd := ((hb.add (((hasDerivAt_id s).mul_const y).pow 2)).sub_const 1).congr_of_eventuallyEq
      hle
    rw [hline.unique hd]
    rw [hle.self_of_nhds] at h0
    simp only [id_eq, one_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rcases hy0.lt_or_eq with h1 | h1
    · have : 0 < 2 * (s * y) * y := by positivity
      linarith
    · rw [← h1] at h0 ⊢
      have h2 : (4 - 2 * s) / 3 < 1 / 2 := by
        by_contra hn
        rw [DualHandles.bump_eq_zero (not_lt.1 hn)] at h0
        norm_num at h0
      have := deriv_bump_neg h2
      linarith
  · have hP : HasDerivAt (fun t : ℝ => profile (t * (y - 1)))
        (deriv profile (s * (y - 1)) * (y - 1)) s := by
      have h1 : HasDerivAt (fun t : ℝ => t * (y - 1)) (y - 1) s := by
        simpa using (hasDerivAt_id s).mul_const (y - 1)
      exact ((contDiff_profile.differentiable (by simp)) _).hasDerivAt.comp s h1
    have hd := hb.sub ((((((hasDerivAt_id s).mul_const (1 + y)).const_sub 2).add hP).mul
      (((hasDerivAt_id s).mul_const y).const_add 1)).div_const 2)
    rw [hline.unique hd]
    simp only [id_eq, one_mul, Pi.add_apply]
    set P := profile (s * (y - 1)) with hPdef
    set P' := deriv profile (s * (y - 1)) with hP'def
    rcases le_or_gt (101 / 100) y with h2 | h2
    · have hu : 3 / 2000 < s * (y - 1) := by nlinarith
      have e1 : P' = 1 := (hasDerivAt_profile_of_pos hu).deriv
      have e2 : P = s * (y - 1) := by
        rw [hPdef, profile_eq_abs (by rw [abs_of_pos (by linarith)]; exact hu.le),
          abs_of_pos (by linarith)]
      rw [e1, e2]
      nlinarith
    · have h3 : |P' * (y - 1)| ≤ 10 * (1 / 100) := by
        rw [abs_mul]
        exact mul_le_mul (abs_deriv_profile_le _) (abs_le.2 ⟨by linarith, by linarith⟩)
          (abs_nonneg _) (by norm_num)
      have h4 : P ≤ 7 / 4 * (1 / 100) := by
        refine (profile_le_abs _).trans ?_
        rw [abs_mul, abs_of_pos (by linarith : 0 < s)]
        exact mul_le_mul hs2 (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
      have h5 := (abs_le.1 h3).2
      have h6 := mul_le_mul (show 18 / 10 ≤ (1 + y) - P' * (y - 1) by linarith)
        (show 17 / 10 ≤ 1 + s * y by nlinarith) (by norm_num) (by linarith)
      have h7 : (2 - s * (1 + y) + P) * y ≤ 1 * y :=
        mul_le_mul_of_nonneg_right (by nlinarith) hy0
      linarith

/-- Up to the distance `999/1000` the equation is negative. -/
theorem edgeEq_neg (β : ℂ) {s : ℝ} (h1 : 3 / 4 ≤ s) (h2 : s ≤ 999 / 1000) :
    edgeEq (β, s) < 0 := by
  have hG : 0 < 2 - s * (1 + ‖β‖) + profile (s * (‖β‖ - 1)) := by
    rcases lt_or_ge (s * (‖β‖ - 1)) (3 / 2000) with h | h
    · have := profile_nonneg (s * (‖β‖ - 1))
      nlinarith
    · have h0 : 0 < s * (‖β‖ - 1) := lt_of_lt_of_le (by norm_num) h
      rw [profile_eq_abs (by rwa [abs_of_pos h0]), abs_of_pos h0]
      linarith
  have hb : bump ((4 - 2 * s) / 3) = 0 := DualHandles.bump_eq_zero (by linarith)
  have hp : 0 < 1 + s * ‖β‖ := by positivity
  show bump ((4 - 2 * s) / 3) - _ * (1 + s * ‖β‖) / 2 < 0
  rw [hb]
  linarith [mul_pos hG hp]

/-- At the distance `7/4` the equation is positive. -/
theorem edgeEq_pos (β : ℂ) : 0 < edgeEq (β, 7 / 4) := by
  have hb : 1 < bump ((4 - 2 * (7 / 4)) / 3) := DualHandles.one_lt_bump (by norm_num)
  rcases le_or_gt (7 / 4 * (‖β‖ - 1)) (-(3 / 2000)) with h | h
  · rw [edgeEq_of_le (p := (β, 7 / 4)) h]
    have := sq_nonneg (7 / 4 * ‖β‖)
    show 0 < bump ((4 - 2 * (7 / 4)) / 3) + (7 / 4 * ‖β‖) ^ 2 - 1
    linarith
  · have hG : 2 - 7 / 4 * (1 + ‖β‖) + profile (7 / 4 * (‖β‖ - 1)) < 0 := by
      have := profile_le_abs (7 / 4 * (‖β‖ - 1))
      rcases abs_cases (7 / 4 * (‖β‖ - 1)) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
    have hp : 0 < 1 + 7 / 4 * ‖β‖ := by positivity
    show 0 < bump ((4 - 2 * (7 / 4)) / 3) - _ * (1 + 7 / 4 * ‖β‖) / 2
    linarith [mul_neg_of_neg_of_pos hG hp]

/-! ### The edge -/

/-- The equation has one zero on each ray, a smooth function of the direction. -/
theorem exists_edge : ∃ τ : ℂ → ℝ, ContDiff ℝ ∞ τ ∧ ∀ β, τ β ∈ Ioo (3 / 4 : ℝ) (7 / 4) ∧
    ∀ s ∈ Icc (3 / 4 : ℝ) (7 / 4),
      (edgeEq (β, s) < 0 ↔ s < τ β) ∧ (0 < edgeEq (β, s) ↔ τ β < s) :=
  MonotoneRoot.exists_contDiff_root (by norm_num)
    (fun β s hs => contDiffAt_edgeEq (lt_of_lt_of_le (by norm_num) hs.1))
    (fun β => edgeEq_neg β le_rfl (by norm_num)) edgeEq_pos fun β s hs => fderiv_edgeEq_pos hs

/-- The length of the ray in the direction `β` from the centre of the ball to the edge. -/
def edge : ℂ → ℝ := exists_edge.choose

/-- The edge is smooth. -/
theorem contDiff_edge : ContDiff ℝ ∞ edge := exists_edge.choose_spec.1

/-- The edge lies between the distances `3/4` and `7/4`. -/
theorem edge_mem (β : ℂ) : edge β ∈ Ioo (3 / 4 : ℝ) (7 / 4) := (exists_edge.choose_spec.2 β).1

/-- Up to the edge the equation is not positive. -/
theorem edgeEq_nonpos_iff (β : ℂ) {s : ℝ} (hs : s ∈ Icc (3 / 4 : ℝ) (7 / 4)) :
    edgeEq (β, s) ≤ 0 ↔ s ≤ edge β := by
  rw [← not_lt, ← not_lt]
  exact not_congr ((exists_edge.choose_spec.2 β).2 s hs).2

/-- At a zero of the equation the ray reaches the edge. -/
theorem edge_eq_of_edgeEq {β : ℂ} {s : ℝ} (hs : s ∈ Icc (3 / 4 : ℝ) (7 / 4))
    (h : edgeEq (β, s) = 0) : edge β = s := by
  obtain ⟨h1, h2⟩ := (exists_edge.choose_spec.2 β).2 s hs
  exact le_antisymm (not_lt.1 fun h' => (h1.2 h').ne h) (not_lt.1 fun h' => (h2.2 h').ne' h)

/-- The edge lies beyond the distance `999/1000`. -/
theorem lt_edge (β : ℂ) : 999 / 1000 < edge β :=
  ((exists_edge.choose_spec.2 β).2 _ ⟨by norm_num, by norm_num⟩).1.1
    (edgeEq_neg β (by norm_num) le_rfl)

/-- In directions of large norm the edge is the boundary of the ball. -/
theorem edge_eq_one {β : ℂ} (h : 101 / 100 ≤ ‖β‖) : edge β = 1 := by
  refine edge_eq_of_edgeEq ⟨by norm_num, by norm_num⟩ ?_
  have h0 : 0 < ‖β‖ - 1 := by linarith
  have hb : bump ((4 - 2 * 1) / 3) = 0 := DualHandles.bump_eq_zero (by norm_num)
  show bump ((4 - 2 * 1) / 3) - (2 - 1 * (1 + ‖β‖) + profile (1 * (‖β‖ - 1))) * _ / 2 = 0
  rw [hb, one_mul, one_mul, profile_eq_abs (by rw [abs_of_pos h0]; linarith), abs_of_pos h0]
  ring

/-! ### The rounded region without the thin handle -/

/-- The rounded region without the thin handle. -/
def ballSide : Set (ℂ × ℂ) :=
  {q | q ∈ region ∧ (3 / 4 ≤ ‖q.1‖ ∨ ‖q.2‖ ^ 2 + bump (2 / 3 * ‖q.1‖) ≤ 1)}

/-- Its points have first coordinate of norm above `1/4`. -/
theorem lt_norm_of_mem_ballSide {q : ℂ × ℂ} (hq : q ∈ ballSide) : 1 / 4 < ‖q.1‖ := by
  by_contra h
  push Not at h
  have := DualHandles.one_lt_bump (r := 2 / 3 * ‖q.1‖) (by linarith)
  rcases hq.2 with h' | h'
  · linarith
  · linarith [sq_nonneg ‖q.2‖]

/-- The equation of the edge in the coordinates of the handle. -/
theorem edgeEq_ray {q : ℂ × ℂ} (h : ‖q.1‖ < 2) :
    edgeEq ((2 - ‖q.1‖)⁻¹ • q.2, 2 - ‖q.1‖) =
      bump (2 / 3 * ‖q.1‖) - (wCoord q + profile (uCoord q)) * (1 + ‖q.2‖) / 2 := by
  have h0 : 0 < 2 - ‖q.1‖ := sub_pos.2 h
  have hn : (2 - ‖q.1‖) * ‖(2 - ‖q.1‖)⁻¹ • q.2‖ = ‖q.2‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 h0).le, mul_inv_cancel_left₀ h0.ne']
  have e1 : (2 - ‖q.1‖) * (1 + ‖(2 - ‖q.1‖)⁻¹ • q.2‖) = 2 - ‖q.1‖ + ‖q.2‖ := by
    rw [mul_add, mul_one, hn]
  have e2 : (2 - ‖q.1‖) * (‖(2 - ‖q.1‖)⁻¹ • q.2‖ - 1) = uCoord q := by
    rw [mul_sub, mul_one, hn, uCoord]
    ring
  rw [edgeEq, hn, e1, e2, wCoord]
  congr 2
  · ring
  · ring

/-- **The rounded region without the thin handle is star-shaped** from the centre of the ball: it
is met by the rays in the intervals up to the edge. -/
theorem mem_ballSide_iff {q : ℂ × ℂ} (h1 : 1 / 4 ≤ ‖q.1‖) (h2 : ‖q.1‖ < 5 / 4) :
    q ∈ ballSide ↔ 2 - ‖q.1‖ ≤ edge ((2 - ‖q.1‖)⁻¹ • q.2) := by
  rw [← edgeEq_nonpos_iff _ ⟨by linarith, by linarith⟩, edgeEq_ray (by linarith)]
  have hp : 0 < 1 + ‖q.2‖ := by positivity
  rcases le_or_gt (3 / 4) ‖q.1‖ with h | h
  · rw [DualHandles.bump_eq_zero (by linarith)]
    refine ⟨fun hq => ?_, fun hq => ⟨⟨h2, ?_⟩, Or.inl h⟩⟩
    · linarith [mul_nonneg hq.1.2 hp.le]
    · by_contra hn
      linarith [mul_neg_of_neg_of_pos (not_le.1 hn) hp]
  · rcases le_or_gt (uCoord q) (-(3 / 2000)) with hu | hu
    · have hu0 : uCoord q < 0 := hu.trans_lt (by norm_num)
      have hw : wCoord q + profile (uCoord q) = 2 - 2 * ‖q.2‖ := by
        rw [profile_eq_abs (by rw [abs_of_neg hu0]; linarith), abs_of_neg hu0, wCoord, uCoord]
        ring
      have hb := DualHandles.bump_nonneg (2 / 3 * ‖q.1‖)
      rw [hw]
      refine ⟨fun hq => ?_, fun hq => ⟨⟨h2, ?_⟩, Or.inr (by nlinarith)⟩⟩
      · have := hq.2.resolve_left (not_le.2 h)
        nlinarith
      · rw [hw]
        nlinarith
    · have hw : wCoord q + profile (uCoord q) < 0 := by
        have := profile_le_abs (uCoord q)
        simp only [uCoord, wCoord] at hu this ⊢
        rcases abs_cases (‖q.1‖ + ‖q.2‖ - 2) with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith
      refine iff_of_false (fun hq => hq.1.2.not_gt hw) ?_
      have := mul_neg_of_neg_of_pos hw hp
      have := DualHandles.bump_nonneg (2 / 3 * ‖q.1‖)
      linarith

end Kirby.HandleRounding

end
