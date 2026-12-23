/-
The closure in the annulus of the crossing of two strands, for the tests of closures.
-/
import Canon.Homfly.SquareTangle
import Canon.Lemmas.Homfly.Rectangle
import Canon.Lemmas.Knot.BallTangleCurves
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The closure of the crossing `σ₁`

One closed curve that runs twice clockwise round the annulus, changing between the radii `5/3` and
`7/3` over the upper half, once above and once below height `0`, and the crossing of the square that
closes to it: both are read off the same two periodic functions `step` and `height`.
-/

noncomputable section

namespace Homfly.CrossingClosure

open Set Metric Knot.BallCurve Filter
open scoped ContDiff Topology

/-- The angle that orders the four quarters of the closed curve: two over the square, two
outside. -/
def phase (s : ℝ) : ℝ := 2 * Real.pi * s - Real.pi / 4

/-- The horizontal step of the curve, from `0` to `1` and back once in a period. -/
def step (s : ℝ) : ℝ := Real.smoothTransition (1 / 2 + Real.sin (phase s))

/-- The height of the curve: it vanishes outside the steps, and the two steps have opposite
signs. -/
def height (s : ℝ) : ℝ :=
  Real.cos (phase s) * Real.smoothTransition (1 - 4 * Real.sin (phase s) ^ 2)

lemma contDiff_step : ContDiff ℝ ∞ step :=
  Real.smoothTransition.contDiff.comp
    (contDiff_const.add (Real.contDiff_sin.comp (by unfold phase; fun_prop)))

lemma contDiff_height : ContDiff ℝ ∞ height :=
  (Real.contDiff_cos.comp (by unfold phase; fun_prop)).mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul
      ((Real.contDiff_sin.comp (by unfold phase; fun_prop)).pow 2))))

lemma phase_add_half (s : ℝ) : phase (s + 1 / 2) = phase s + Real.pi := by
  rw [phase, phase]; ring

lemma step_add_half (s : ℝ) : step (s + 1 / 2) = 1 - step s := by
  rw [step, step, phase_add_half, Real.sin_add_pi, Real.smoothTransition, Real.smoothTransition,
    eq_sub_iff_add_eq,
    show 1 - (1 / 2 + -Real.sin (phase s)) = 1 / 2 + Real.sin (phase s) by ring,
    show 1 - (1 / 2 + Real.sin (phase s)) = 1 / 2 + -Real.sin (phase s) by ring,
    add_comm (expNegInvGlue (1 / 2 + Real.sin (phase s))) _, ← add_div]
  refine div_self ?_
  have := Real.smoothTransition.pos_denom (1 / 2 + -Real.sin (phase s))
  rw [show 1 - (1 / 2 + -Real.sin (phase s)) = 1 / 2 + Real.sin (phase s) by ring] at this
  exact this.ne'

lemma height_add_half (s : ℝ) : height (s + 1 / 2) = -height s := by
  rw [height, height, phase_add_half, Real.sin_add_pi, Real.cos_add_pi, neg_sq, neg_mul]

/-- Half a period later the curve is at another point over the same angle. -/
lemma no_meet (s : ℝ) : ¬(step (s + 1 / 2) = step s ∧ height (s + 1 / 2) = height s) := by
  rintro ⟨h, h'⟩
  rw [step_add_half] at h
  rw [height_add_half] at h'
  have hh : step s = 1 / 2 := by linarith
  have h0 : height s = 0 := by linarith
  have lo : -(1 / 2) < Real.sin (phase s) := by
    by_contra hc
    rw [step, Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hc])] at hh
    norm_num at hh
  have hi : Real.sin (phase s) < 1 / 2 := by
    by_contra hc
    rw [step, Real.smoothTransition.one_of_one_le (by linarith [not_lt.1 hc])] at hh
    norm_num at hh
  have hb : Real.sin (phase s) ^ 2 < 1 / 4 := by nlinarith
  rcases mul_eq_zero.1 h0 with h0 | h0
  · nlinarith [Real.sin_sq_add_cos_sq (phase s)]
  · exact (Real.smoothTransition.pos_of_pos (by linarith)).ne' h0

lemma periodic_step : Function.Periodic step 1 := fun s => by
  rw [show s + 1 = s + 1 / 2 + 1 / 2 by ring, step_add_half, step_add_half]; ring

lemma periodic_height : Function.Periodic height 1 := fun s => by
  rw [show s + 1 = s + 1 / 2 + 1 / 2 by ring, height_add_half, height_add_half, neg_neg]

/-- Between the steps the curve is at the outer radius and at height `0`. -/
lemma outer {s : ℝ} (hs : s ∈ Icc (5 / 24) (13 / 24)) : step s = 1 ∧ height s = 0 := by
  have hb : 1 / 2 ≤ Real.sin (phase s) := by
    rw [← Real.cos_sub_pi_div_two, ← Real.cos_abs, ← Real.cos_pi_div_three]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) ?_
    rw [abs_le, phase]
    constructor <;> nlinarith [Real.pi_pos, hs.1, hs.2]
  exact ⟨Real.smoothTransition.one_of_one_le (by linarith),
    mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by nlinarith))⟩

/-- Between the steps back and forth the curve is at the inner radius and at height `0`. -/
lemma inner' {s : ℝ} (hs : s ∈ Icc (17 / 24) (25 / 24)) : step s = 0 ∧ height s = 0 := by
  have h := outer (s := s - 1 / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [show s = s - 1 / 2 + 1 / 2 by ring, step_add_half, height_add_half, h.1, h.2]
  norm_num

lemma step_mem (s : ℝ) : step s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The strand number `i` of the crossing. -/
def strand (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (1 + step ((i : ℝ) / 2 + t / 4)) (1 - t) (height ((i : ℝ) / 2 + t / 4))

lemma contDiff_strand (i : Fin 2) : ContDiff ℝ ∞ (strand i) :=
  contDiff_vec (contDiff_const.add (contDiff_step.comp (by fun_prop))) (by fun_prop)
    (contDiff_height.comp (by fun_prop))

lemma strand_ends : strand 0 0 = vec 1 1 0 ∧ strand 0 1 = vec 2 0 0 ∧ strand 1 0 = vec 2 1 0 ∧
    strand 1 1 = vec 1 0 0 := by
  have h1 := outer (s := 1 / 4) (by norm_num)
  have h2 := outer (s := 1 / 2) (by norm_num)
  have h3 := inner' (s := 3 / 4) (by norm_num)
  have h4 := inner' (s := 1) (by norm_num)
  have h0 : step 0 = 0 ∧ height 0 = 0 := by
    rwa [← periodic_step 0, ← periodic_height 0, zero_add]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [strand, vec_eq_iff, h0, h1, h2, h3]

lemma deriv_strand_one (i : Fin 2) (t : ℝ) : deriv (strand i) t 1 = -1 := by
  have h := (EuclideanSpace.proj (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
    (((contDiff_strand i).differentiable (by simp)).differentiableAt.hasDerivAt (x := t))
  refine h.unique ?_
  simpa [Function.comp_def, strand] using (hasDerivAt_id' t).const_sub 1

/-- The crossing with vertical parallel. -/
def crossingCurves : FramedCurves :=
  ⟨2, 0, fun i => (strand i, fun _ => vertical), Fin.elim0⟩

lemma crossing_mem : IsSurfaceTangle (PlanarAlgebra.standardBox 2) (squareTop 2) (squareBottom 2)
    crossingCurves := by
  refine ⟨fun i => ⟨contDiff_strand i, contDiff_const, fun t _ => ⟨fun h => ?_, fun b h => ?_⟩⟩,
    fun j => j.elim0, fun i i' t ht t' ht' h => ?_, fun j => j.elim0, fun _ j => j.elim0,
    fun i t ht => ?_, fun j => j.elim0, ?_, ?_, fun _ => ⟨rfl, rfl⟩⟩
  · have h1 := deriv_strand_one i t
    change deriv (strand i) t = 0 at h
    simp [h] at h1
  · have h1 := deriv_strand_one i t
    have e1 := congrArg (fun p => p 1) h
    have e2 := congrArg (fun p => p 2) h
    simp [crossingCurves, vertical, h1] at e1 e2
    simp [e1] at e2
  · obtain ⟨hx, hy, hz⟩ := vec_eq_iff.1 h
    obtain rfl : t = t' := by linarith
    refine ⟨?_, rfl⟩
    fin_cases i <;> fin_cases i' <;> first | rfl | exfalso
    all_goals
      refine no_meet (t / 4) ?_
      norm_num [add_comm (t / 4)] at hx hz ⊢
      constructor <;> linarith
  · rw [thickening, mem_preimage, PlanarAlgebra.standardBox_eq, Complex.interior_reProdIm,
      interior_Icc, interior_Icc]
    have hm := step_mem ((i : ℝ) / 2 + t / 4)
    refine ⟨?_, ?_⟩ <;> simp [shadow, crossingCurves, strand] <;> constructor <;>
      linarith [ht.1, ht.2, hm.1, hm.2]
  · obtain ⟨e, -, e', -⟩ := strand_ends
    rw [squareTop, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    show strand i 0 = onPlane (⟨((i : Fin 2) : ℝ) + 1, 1⟩ : ℂ)
    obtain rfl | rfl := Fin.exists_fin_two.1 (⟨i, rfl⟩ : ∃ j : Fin 2, j = i)
    · rw [e]; ext k; fin_cases k <;> simp [onPlane]
    · rw [e']; ext k; fin_cases k <;> simp [onPlane]; norm_num
  · obtain ⟨-, e, -, e'⟩ := strand_ends
    rw [squareBottom, ← range_comp]
    show range (fun i : Fin 2 => strand i 1) = _
    ext p
    simp only [mem_range, Fin.exists_fin_two, Function.comp_apply]
    rw [e, e']
    simp [PiLp.ext_iff, Fin.forall_fin_succ, onPlane, eq_comm]
    norm_num
    tauto

/-- The crossing as a tangle of the square. -/
def crossing : NTangle 2 := ⟨crossingCurves, crossing_mem⟩

lemma crossing_isBraid : crossing.IsBraid :=
  ⟨rfl, fun i => ⟨fun s _ t _ hst => by simpa [crossing, crossingCurves, strand] using hst,
    fun t _ => ⟨1, 0, one_pos, by
      show vertical = (1 : ℝ) • vertical + (0 : ℝ) • deriv (strand i) t
      simp⟩⟩⟩

/-- The closed curve: twice round the annulus. -/
def loop (s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec (closureRadius 2 (1 + step s) * Real.cos (Real.pi - 4 * Real.pi * s))
    (closureRadius 2 (1 + step s) * Real.sin (Real.pi - 4 * Real.pi * s)) (height s)

lemma contDiff_loop : ContDiff ℝ ∞ loop := by
  have h := contDiff_step
  refine contDiff_vec ?_ ?_ contDiff_height <;> unfold closureRadius <;> fun_prop

lemma periodic_loop : Function.Periodic loop 1 := fun s => by
  have e : Real.pi - 4 * Real.pi * (s + 1) =
      Real.pi - 4 * Real.pi * s - (2 : ℕ) * (2 * Real.pi) := by
    push_cast; ring
  rw [loop, loop, periodic_step, periodic_height, e, Real.cos_sub_nat_mul_two_pi,
    Real.sin_sub_nat_mul_two_pi]

/-- The closed curve with vertical parallel. -/
def loopCurves : FramedCurves :=
  ⟨0, 1, Fin.elim0, fun _ => (loop, fun _ => vertical)⟩

lemma radius_mem (s : ℝ) : closureRadius 2 (1 + step s) ∈ Ioo (1 : ℝ) 3 := by
  have h := step_mem s
  norm_num [closureRadius]
  constructor <;> linarith [h.1, h.2]

lemma loop_mem : IsSurfaceTangle annulus ∅ ∅ loopCurves := by
  refine ⟨fun i => i.elim0, fun i => ⟨contDiff_loop, contDiff_const, periodic_loop, fun _ => rfl,
    fun s => ?_⟩, fun i => i.elim0, fun i j s hs t ht h => ⟨Subsingleton.elim (α := Fin 1) _ _, ?_⟩,
    fun i => i.elim0, fun i => i.elim0, fun i s => ?_, ?_, ?_, fun i => i.elim0⟩
  · show deriv loop s ≠ 0 ∧ ∀ a : ℝ, vertical ≠ a • deriv loop s
    have hr : DifferentiableAt ℝ (fun u => closureRadius 2 (1 + step u)) s := by
      have h : ContDiff ℝ ∞ (fun u => closureRadius 2 (1 + step u)) := by
        have h := contDiff_step
        unfold closureRadius; fun_prop
      exact (h.differentiable (by simp)).differentiableAt
    have hθ : HasDerivAt (fun u => Real.pi - 4 * Real.pi * u) (-(4 * Real.pi)) s := by
      simpa using ((hasDerivAt_id' s).const_mul (4 * Real.pi)).const_sub Real.pi
    set θ := Real.pi - 4 * Real.pi * s
    have hd : deriv loop s = _ :=
      (hasDerivAt_vec (hr.hasDerivAt.mul hθ.cos) (hr.hasDerivAt.mul hθ.sin)
        ((contDiff_height.differentiable (by simp)) s).hasDerivAt).deriv
    have key : deriv loop s 0 * Real.sin θ - deriv loop s 1 * Real.cos θ =
        4 * Real.pi * closureRadius 2 (1 + step s) := by
      rw [hd, vec_apply_zero, vec_apply_one]
      linear_combination (4 * Real.pi * closureRadius 2 (1 + step s)) *
        Real.sin_sq_add_cos_sq θ
    have hne : 4 * Real.pi * closureRadius 2 (1 + step s) ≠ 0 :=
      mul_ne_zero (by positivity) (by linarith [(radius_mem s).1])
    refine ⟨fun h => hne ?_, fun a h => ?_⟩
    · rw [← key, h]; simp
    · have h0 := congrArg (fun p => p 0) h
      have h1 := congrArg (fun p => p 1) h
      have h2 := congrArg (fun p => p 2) h
      simp [vertical] at h0 h1 h2
      rcases h0 with rfl | h0
      · simp at h2
      rcases h1 with rfl | h1
      · simp at h2
      exact hne (by rw [← key, h0, h1]; ring)
  · obtain ⟨hx, hy, hz⟩ := vec_eq_iff.1 h
    have hsq : closureRadius 2 (1 + step s) ^ 2 = closureRadius 2 (1 + step t) ^ 2 := by
      linear_combination (closureRadius 2 (1 + step s) * Real.cos (Real.pi - 4 * Real.pi * s) +
          closureRadius 2 (1 + step t) * Real.cos (Real.pi - 4 * Real.pi * t)) * hx +
        (closureRadius 2 (1 + step s) * Real.sin (Real.pi - 4 * Real.pi * s) +
          closureRadius 2 (1 + step t) * Real.sin (Real.pi - 4 * Real.pi * t)) * hy +
        (-closureRadius 2 (1 + step s) ^ 2) *
          Real.sin_sq_add_cos_sq (Real.pi - 4 * Real.pi * s) +
        closureRadius 2 (1 + step t) ^ 2 * Real.sin_sq_add_cos_sq (Real.pi - 4 * Real.pi * t)
    have hr := (pow_left_inj₀ (by linarith [(radius_mem s).1]) (by linarith [(radius_mem t).1])
      two_ne_zero).1 hsq
    have hne : closureRadius 2 (1 + step t) ≠ 0 := by linarith [(radius_mem t).1]
    rw [hr] at hx hy
    have hang : ((Real.pi - 4 * Real.pi * s : ℝ) : Real.Angle) = (Real.pi - 4 * Real.pi * t : ℝ) :=
      Real.Angle.cos_sin_inj (mul_left_cancel₀ hne hx) (mul_left_cancel₀ hne hy)
    obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 hang
    have hm' : 2 * (t - s) = (m : ℝ) := by
      refine mul_left_cancel₀ Real.two_pi_pos.ne' ?_
      linarith
    have hstep : step s = step t := by
      simp [closureRadius] at hr
      linarith
    have hlo : -2 < m := by exact_mod_cast (show (-2 : ℝ) < m by linarith [hs.2, ht.1])
    have hhi : m < 2 := by exact_mod_cast (show (m : ℝ) < 2 by linarith [hs.1, ht.2])
    interval_cases m
    · obtain rfl : s = t + 1 / 2 := by norm_num at hm'; linarith
      exact absurd ⟨hstep, hz⟩ (no_meet t)
    · norm_num at hm'; linarith
    · obtain rfl : t = s + 1 / 2 := by norm_num at hm'; linarith
      exact absurd ⟨hstep.symm, hz.symm⟩ (no_meet s)
  · refine mem_interior.2 ⟨ball 0 3 \ closedBall 0 1, fun w hw => ⟨ball_subset_closedBall hw.1,
      fun h => hw.2 (ball_subset_closedBall h)⟩, isOpen_ball.sdiff isClosed_closedBall, ?_⟩
    have hn : ‖shadow (loop s)‖ = closureRadius 2 (1 + step s) := by
      rw [Complex.norm_def, Real.sqrt_eq_iff_mul_self_eq (Complex.normSq_nonneg _)
        (by linarith [(radius_mem s).1])]
      simp [Complex.normSq_apply, shadow, loop]
      linear_combination (closureRadius 2 (1 + step s) ^ 2) *
        Real.sin_sq_add_cos_sq (4 * Real.pi * s)
    exact ⟨by simpa [loopCurves, hn] using (radius_mem s).2,
      by simpa [loopCurves, hn] using (radius_mem s).1⟩
  · rw [image_empty]; exact range_eq_empty (ι := Fin 0) _
  · rw [image_empty]; exact range_eq_empty (ι := Fin 0) _

/-- The closed curve as a tangle of the annulus. -/
def loopTangle : {L // IsSurfaceTangle annulus ∅ ∅ L} := ⟨loopCurves, loop_mem⟩

lemma differentiableAt_place (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (placeInAnnulus n) p := by
  refine differentiableAt_euclidean.2 fun k => ?_
  fin_cases k <;> simp [placeInAnnulus, closureRadius] <;> fun_prop

lemma fderiv_place_vertical (n : ℕ) (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (placeInAnnulus n) p vertical = vertical := by
  have hl : HasDerivAt (fun u : ℝ => p + u • vertical) vertical 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const vertical).const_add p
  have hc := ((differentiableAt_place n (p + (0 : ℝ) • vertical)).hasFDerivAt.comp_hasDerivAt 0
    hl).deriv
  rw [zero_smul, add_zero] at hc
  rw [← hc]
  have e : (placeInAnnulus n ∘ fun u : ℝ => p + u • vertical) =
      fun u : ℝ => placeInAnnulus n p + u • vertical := by
    funext u; ext k
    fin_cases k <;> simp [placeInAnnulus, vertical]
  rw [e]
  exact (((hasDerivAt_id' (0 : ℝ)).smul_const vertical).const_add
    (placeInAnnulus n p)).deriv.trans (one_smul ℝ _)

/-- A quarter of the closed curve, in its own parameter. -/
lemma quarter (k : ℝ) :
    framedPointsOn (fun t => loop (k + t / 4)) (fun _ => vertical) (Icc 0 1) =
      framedPointsOn loop (fun _ => vertical) (Icc k (k + 1 / 4)) := by
  have hd : ∀ t, deriv (fun u => loop (k + u / 4)) t = (1 / 4 : ℝ) • deriv loop (k + t / 4) :=
    fun t => ((contDiff_loop.differentiable (by simp) _).hasDerivAt.scomp t
      (((hasDerivAt_id' t).div_const 4).const_add k)).deriv
  ext q
  constructor
  · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
    exact ⟨k + t / 4, ⟨by linarith [ht.1], by linarith [ht.2]⟩, a / 4, e, b / 4, by linarith, he,
      by rw [hd, smul_smul, smul_smul]; ring_nf⟩
  · rintro ⟨s, hs, a, e, b, ha, he, rfl⟩
    refine ⟨4 * (s - k), ⟨by linarith [hs.1], by linarith [hs.2]⟩, a * 4, e, b * 4, by linarith, he,
      ?_⟩
    dsimp only
    rw [hd, smul_smul, smul_smul, show k + 4 * (s - k) / 4 = s by ring]
    ring_nf

lemma placed_strand (i : Fin 2) :
    (fun q => (placeInAnnulus 2 q.1, fderiv ℝ (placeInAnnulus 2) q.1 q.2.1,
      fderiv ℝ (placeInAnnulus 2) q.1 q.2.2)) ''
        framedPointsOn (strand i) (fun _ => vertical) (Icc 0 1) =
      framedPointsOn loop (fun _ => vertical) (Icc ((i : ℝ) / 2) ((i : ℝ) / 2 + 1 / 4)) := by
  rw [← quarter, show (fun t => loop ((i : ℝ) / 2 + t / 4)) =
    fun t => placeInAnnulus 2 (strand i t) from ?_]
  · have h1 : ∀ t, fderiv ℝ (placeInAnnulus 2) (strand i t) (deriv (strand i) t) =
        deriv (fun u => placeInAnnulus 2 (strand i u)) t := fun t =>
      (((differentiableAt_place 2 _).hasFDerivAt.comp_hasDerivAt t
        ((contDiff_strand i).differentiable (by simp) t).hasDerivAt).deriv).symm
    ext q
    constructor
    · rintro ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, rfl⟩
      exact ⟨t, ht, a, e, b, ha, he, by simp [h1, fderiv_place_vertical]⟩
    · rintro ⟨t, ht, a, e, b, ha, he, rfl⟩
      exact ⟨_, ⟨t, ht, a, e, b, ha, he, rfl⟩, by simp [h1, fderiv_place_vertical]⟩
  · funext t
    have e : Real.pi - 4 * Real.pi * ((i : ℝ) / 2 + t / 4) =
        Real.pi * (1 - t) - ((i : ℕ) : ℝ) * (2 * Real.pi) := by ring
    rw [loop, e, Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi]
    ext k; fin_cases k <;> simp [placeInAnnulus, strand]

lemma closing_arc (j : Fin 2) :
    framedPointsOn (closingArc 2 j) (fun _ => vertical) (Icc 0 1) =
      framedPointsOn loop (fun _ => vertical)
        (Icc (3 / 4 - (j : ℝ) / 2) (3 / 4 - (j : ℝ) / 2 + 1 / 4)) := by
  rw [← quarter]
  have key : ∀ t ∈ Ioo (-1 / 6 : ℝ) (7 / 6),
      closingArc 2 j t = loop (3 / 4 - (j : ℝ) / 2 + t / 4) := by
    intro t ht
    have hs : step (3 / 4 - (j : ℝ) / 2 + t / 4) = (j : ℝ) ∧
        height (3 / 4 - (j : ℝ) / 2 + t / 4) = 0 := by
      fin_cases j
      · simpa using inner' (s := 3 / 4 + t / 4) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · have := outer (s := 1 / 4 + t / 4) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        norm_num at this ⊢
        exact this
    have e : Real.pi - 4 * Real.pi * (3 / 4 - (j : ℝ) / 2 + t / 4) =
        -(Real.pi * t) - ((1 - (j : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [loop, hs.1, hs.2, e, Real.cos_sub_int_mul_two_pi, Real.sin_sub_int_mul_two_pi,
      add_comm (1 : ℝ) (j : ℝ)]
    ext k; fin_cases k <;> simp [closingArc]
  have hev : ∀ t ∈ Icc (0 : ℝ) 1, closingArc 2 j t = loop (3 / 4 - (j : ℝ) / 2 + t / 4) ∧
      deriv (closingArc 2 j) t = deriv (fun u => loop (3 / 4 - (j : ℝ) / 2 + u / 4)) t :=
    fun t ht => by
      have h : closingArc 2 j =ᶠ[𝓝 t] fun u => loop (3 / 4 - (j : ℝ) / 2 + u / 4) :=
        eventuallyEq_of_mem (Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])) key
      exact ⟨h.eq_of_nhds, h.deriv_eq⟩
  ext q
  constructor <;> rintro ⟨t, ht, a, e, b, ha, he, rfl⟩ <;>
    exact ⟨t, ht, a, e, b, ha, he, by rw [(hev t ht).1, (hev t ht).2]⟩

/-- **The crossing closes to one curve.** The crossing of two strands is a braid, its first strand
ends at the second point, and its closure is a single closed curve with the two points over angle
`π / 2` and radius `2` at heights `1` and `-1`. -/
theorem crossing_closure :
    ∃ (T : NTangle 2) (L : {L // IsSurfaceTangle annulus ∅ ∅ L}), T.IsBraid ∧
      (∃ i, (T.1.2.2.1 i).1 0 = onPlane ⟨1, 1⟩ ∧ (T.1.2.2.1 i).1 1 = onPlane ⟨2, 0⟩) ∧
      T.IsClosure L ∧ L.1.1 = 0 ∧ L.1.2.1 = 1 ∧
      (∃ q ∈ L.1.points, q.1 = !₂[0, 2, 1]) ∧ ∃ q ∈ L.1.points, q.1 = !₂[0, 2, -1] := by
  have hr : loopTangle.1.points = framedPointsOn loop (fun _ => vertical) univ := by
    ext q; simp [FramedCurves.points, loopTangle, loopCurves]
  have h8 : step (1 / 8) = 1 / 2 ∧ height (1 / 8) = 1 := by
    have hp : phase (1 / 8) = 0 := by rw [phase]; ring
    have hs := step_add_half (1 / 8)
    rw [step, step, phase_add_half, hp] at hs
    simp at hs
    refine ⟨?_, by rw [height, hp]; simp⟩
    rw [step, hp]; simp; linarith
  have hup : loop (1 / 8) = !₂[0, 2, 1] := by
    rw [loop, h8.1, h8.2, show Real.pi - 4 * Real.pi * (1 / 8) = Real.pi / 2 by ring]
    ext k
    fin_cases k <;> norm_num [closureRadius]
    simp [vec]
  have hdown : loop (5 / 8) = !₂[0, 2, -1] := by
    have e : Real.pi - 4 * Real.pi * (1 / 8 + 1 / 2) =
        Real.pi / 2 - ((1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [show (5 / 8 : ℝ) = 1 / 8 + 1 / 2 by norm_num, loop, e, step_add_half, height_add_half,
      Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi, h8.1, h8.2]
    ext k
    fin_cases k <;> norm_num [closureRadius]
    simp [vec]
  refine ⟨crossing, loopTangle, crossing_isBraid, ⟨(0 : Fin 2), ?_, ?_⟩, ⟨crossing, rfl, ?_⟩, rfl,
    rfl, ?_, ?_⟩
  · show strand 0 0 = _
    rw [strand_ends.1]; ext k; fin_cases k <;> simp [onPlane]
  · show strand 0 1 = _
    rw [strand_ends.2.1]; ext k; fin_cases k <;> simp [onPlane]
  · have hs : crossing.1.points =
        ⋃ i : Fin 2, framedPointsOn (strand i) (fun _ => vertical) (Icc 0 1) := by
      ext q; simp [FramedCurves.points, crossing, crossingCurves]
    rw [hr, hs, image_iUnion]
    simp only [placed_strand, closing_arc]
    ext q
    constructor
    · rintro ⟨s, -, a, e, b, ha, he, rfl⟩
      have hf0 : 0 ≤ Int.fract s := Int.fract_nonneg s
      have hf1 : Int.fract s < 1 := Int.fract_lt_one s
      have hp : Function.Periodic (deriv loop) 1 := fun x => by
        rw [← deriv_comp_add_const loop 1 x, funext periodic_loop]
      have e1 : loop s = loop (Int.fract s) ∧ deriv loop s = deriv loop (Int.fract s) := by
        constructor
        · conv_lhs => rw [← Int.fract_add_floor s]
          simpa using (periodic_loop.int_mul ⌊s⌋) (Int.fract s)
        · conv_lhs => rw [← Int.fract_add_floor s]
          simpa using (hp.int_mul ⌊s⌋) (Int.fract s)
      rw [e1.1, e1.2]
      simp only [mem_union, mem_iUnion, Fin.exists_fin_two]
      rcases le_total (Int.fract s) (1 / 4) with h | h
      · exact Or.inl (Or.inl ⟨_, mem_Icc.2 ⟨by norm_num, by norm_num; linarith⟩,
          a, e, b, ha, he, rfl⟩)
      rcases le_total (Int.fract s) (1 / 2) with h' | h'
      · exact Or.inr (Or.inr ⟨_, mem_Icc.2 ⟨by norm_num; linarith, by norm_num; linarith⟩,
          a, e, b, ha, he, rfl⟩)
      rcases le_total (Int.fract s) (3 / 4) with h'' | h''
      · exact Or.inl (Or.inr ⟨_, mem_Icc.2 ⟨by norm_num; linarith, by norm_num; linarith⟩,
          a, e, b, ha, he, rfl⟩)
      · exact Or.inr (Or.inl ⟨_, mem_Icc.2 ⟨by norm_num; linarith, by norm_num; linarith⟩,
          a, e, b, ha, he, rfl⟩)
    · simp only [mem_union, mem_iUnion]
      rintro (⟨_, s, -, h⟩ | ⟨_, s, -, h⟩) <;> exact ⟨s, mem_univ _, h⟩
  · refine ⟨(loop (1 / 8), (1 : ℝ) • deriv loop (1 / 8),
      (1 : ℝ) • vertical + (0 : ℝ) • deriv loop (1 / 8)),
      hr ▸ ⟨1 / 8, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, ?_⟩
    exact hup
  · refine ⟨(loop (5 / 8), (1 : ℝ) • deriv loop (5 / 8),
      (1 : ℝ) • vertical + (0 : ℝ) • deriv loop (5 / 8)),
      hr ▸ ⟨5 / 8, mem_univ _, 1, 1, 0, one_pos, one_pos, rfl⟩, ?_⟩
    exact hdown

end Homfly.CrossingClosure

end
