/-
The knot of a one bridge braid in the solid torus, on the surface of genus two.
-/
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Angles
import Canon.Lemmas.FloerLinks.Greene.SolidTorusBraid.Winding
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The knot of a one bridge braid on the surface

The meridian angle `braidAngle` follows the segment and is constant near the whole turns, so the
curve meets the meridian disc of the feet at the angles `crossingAngle`.  After `w` turns it runs
over the tunnel: there the height is a multiple of the sine of the turn, so the curve is smooth.

## Main results

* `braidKnot`: the knot, with `braidKnot_eq` for its points in the coordinates of the surface.
* `braidKnot_mem`: it lies on both sides.
* `surfacePoint_eq_iff`: when two points in these coordinates agree.
-/

open Set Filter Manifold3 Manifold3.TunnelOne
open scoped Topology ContDiff Manifold

noncomputable section

namespace FloerLinks.Greene.SolidTorusBraid

open Knot.SphereTunnel (S3)

/-! ### The coordinates -/

/-- The meridian radius depends on the cosine of the angle alone. -/
theorem meridRadius_congr {a a' : ℝ} (h : Real.cos a = Real.cos a') :
    meridRadius a = meridRadius a' := by
  rw [meridRadius, meridRadius, h]

/-- The plane point repeats after a whole turn. -/
theorem planePoint_add_intCast (a x : ℝ) (d : ℤ) : planePoint a (x + d) = planePoint a x := by
  rw [planePoint, planePoint]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨d, by push_cast; ring⟩

/-- The hole function repeats after a whole turn. -/
theorem holeFn_add_intCast (a x : ℝ) (d : ℤ) : holeFn a (x + d) = holeFn a x := by
  rw [← holeFn_eq, ← holeFn_eq, planePoint_add_intCast]

/-- The height repeats after a whole turn. -/
theorem surfaceHeight_add_intCast (a x : ℝ) (d : ℤ) :
    surfaceHeight a (x + d) = surfaceHeight a x := by
  rw [surfaceHeight, surfaceHeight, holeFn_add_intCast, heightFactor, heightFactor,
    planePoint_add_intCast]

/-- The hole function depends on the cosine of the angle alone. -/
theorem holeFn_congr {a a' : ℝ} (h : Real.cos a = Real.cos a') (x : ℝ) :
    holeFn a x = holeFn a' x := by
  rw [holeFn, holeFn, meridRadius_congr h]

/-- The height factor depends on the cosine of the angle alone. -/
theorem heightFactor_congr {a a' : ℝ} (h : Real.cos a = Real.cos a') (x : ℝ) :
    heightFactor a x = heightFactor a' x := by
  simp only [heightFactor, planePoint, meridRadius_congr h]

/-- The axial coordinate depends on the cosine of the angle alone. -/
theorem axial_congr {a a' : ℝ} (h : Real.cos a = Real.cos a') : axial a = axial a' := by
  rw [axial, axial, meridRadius_congr h]

/-- The coordinate along the axis determines the cosine of the angle. -/
theorem cos_eq_of_axial_eq {a a' : ℝ} (h : axial a = axial a') : Real.cos a = Real.cos a' := by
  rw [axial, axial, div_eq_div_iff (denom_meridRadius_pos a).ne' (denom_meridRadius_pos a').ne',
    denom, denom] at h
  have hsq : meridRadius a ^ 2 = meridRadius a' ^ 2 :=
    mul_right_cancel₀ offset_bounds.2.1.ne' (by linear_combination h)
  have hR := (sq_eq_sq₀ (meridRadius_pos a).le (meridRadius_pos a').le).1 hsq
  rw [meridRadius, meridRadius] at hR
  have hm : meridHalf ≠ 0 := ne_of_gt (lt_trans (by norm_num) meridHalf_bounds.1)
  linarith [mul_left_cancel₀ hm (add_left_cancel hR)]

/-- The normalised point is a doubled point at half the turn. -/
theorem surfaceUnit_eq_doubledPoint (a x : ℝ) :
    surfaceUnit a x = doubledPoint (surfaceHeight a x, axial a) (Real.pi * x) := by
  rw [surfaceUnit, doubledPoint, surfaceNorm, surfaceVec, doubledVec,
    show 2 * (Real.pi * x) = 2 * Real.pi * x by ring]

/-- **Two points of the surface agree** when their heights and cosines agree and their turns
differ by a whole number. -/
theorem surfacePoint_eq_iff {a x a' x' : ℝ} :
    surfacePoint a x = surfacePoint a' x' ↔
      surfaceHeight a x = surfaceHeight a' x' ∧ Real.cos a = Real.cos a' ∧
        ∃ d : ℤ, x = x' + d := by
  constructor
  · intro h
    have h' : surfaceUnit a x = surfaceUnit a' x' := congrArg Subtype.val h
    rw [surfaceUnit_eq_doubledPoint, surfaceUnit_eq_doubledPoint] at h'
    obtain ⟨hW, hc, hs⟩ := doubledPoint_eq h'
    obtain ⟨d, hd⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
    refine ⟨(Prod.ext_iff.1 hW).1, cos_eq_of_axial_eq (Prod.ext_iff.1 hW).2, d, ?_⟩
    exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  · rintro ⟨hh, hc, d, rfl⟩
    refine Subtype.ext ?_
    show surfaceUnit a (x' + d) = surfaceUnit a' x'
    rw [surfaceUnit, surfaceUnit, surfaceNorm, surfaceNorm, surfaceVec, surfaceVec, hh,
      axial_congr hc, show 2 * Real.pi * (x' + d) = 2 * Real.pi * x' + d * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The meridian radius is smooth. -/
theorem contDiff_meridRadius : ContDiff ℝ ∞ meridRadius := by
  unfold meridRadius; fun_prop

/-- The axial coordinate is smooth. -/
theorem contDiff_axial : ContDiff ℝ ∞ axial :=
  ((contDiff_meridRadius.pow 2).sub contDiff_const).div
    ((contDiff_const.mul (contDiff_meridRadius.pow 2)).add contDiff_const) fun a =>
      (denom_meridRadius_pos a).ne'

/-- The root of the height factor is smooth. -/
theorem contDiff_sqrt_heightFactor :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => √(heightFactor p.1 p.2) := by
  have hR : ContDiff ℝ ∞ fun p : ℝ × ℝ => meridRadius p.1 :=
    contDiff_meridRadius.comp contDiff_fst
  have hP : ContDiff ℝ ∞ fun p : ℝ × ℝ => planePoint p.1 p.2 :=
    (Complex.ofRealCLM.contDiff.comp hR).mul
      (((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
        contDiff_const).cexp)
  have hd : ContDiff ℝ ∞ fun p : ℝ × ℝ => holeDist (planePoint p.1 p.2) :=
    (contDiff_normSq.comp (hP.sub contDiff_const)).div_const _
  have hk : ContDiff ℝ ∞ tunnelFactor := exists_tunnelFactor.choose_spec.1
  refine ContDiff.sqrt ?_ fun p => (heightFactor_pos _ _).ne'
  refine ((contDiff_const.mul (hk.comp hd)).mul (contDiff_const.mul ?_)).div ?_ fun p =>
    (mul_pos (pow_pos (denom_meridRadius_pos p.1) 2) (pow_pos chartRadius_spec.1 2)).ne'
  · exact (contDiff_const.add hR).mul (hR.add contDiff_const)
  · exact (((contDiff_const.mul (hR.pow 2)).add contDiff_const).pow 2).mul contDiff_const

/-- The height is smooth off the rim of the hole. -/
theorem contDiffAt_surfaceHeight {p : ℝ × ℝ} (h : 0 < holeFn p.1 p.2) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => surfaceHeight p.1 p.2) p := by
  refine ((Real.contDiff_sin.comp contDiff_fst).mul contDiff_sqrt_heightFactor).contDiffAt.mul
    (ContDiffAt.sqrt ?_ h.ne')
  refine ContDiff.contDiffAt ?_
  unfold holeFn meridRadius
  fun_prop

/-- Points turned to the back are off the hole. -/
theorem holeFn_pos_of_cos_nonpos {a x : ℝ} (h : Real.cos (2 * Real.pi * x) ≤ 0) :
    0 < holeFn a x := by
  have hR := meridRadius_pos a
  have hl := lowEnd_bounds.1
  have hh := highEnd_bounds.1
  have e : holeFn a x = meridRadius a ^ 2 + lowEnd * highEnd +
      (lowEnd + highEnd) * meridRadius a * -Real.cos (2 * Real.pi * x) := by
    rw [holeFn]; ring
  have : 0 ≤ (lowEnd + highEnd) * meridRadius a * -Real.cos (2 * Real.pi * x) :=
    mul_nonneg (mul_nonneg (by linarith) hR.le) (by linarith)
  have : 0 < lowEnd * highEnd := mul_pos (by linarith) (by linarith)
  nlinarith [sq_nonneg (meridRadius a)]

/-- Points of radius outside the range of the hole are off the hole. -/
theorem holeFn_pos_of_radius {a : ℝ} (h : meridRadius a < lowEnd ∨ highEnd < meridRadius a)
    (x : ℝ) : 0 < holeFn a x := by
  have hR := meridRadius_pos a
  have hlh : lowEnd < highEnd := by linarith [lowEnd_bounds.2, highEnd_bounds.1]
  have hl := lowEnd_bounds.1
  have : 0 ≤ (lowEnd + highEnd) * meridRadius a * (1 - Real.cos (2 * Real.pi * x)) :=
    mul_nonneg (mul_nonneg (by linarith) hR.le) (by linarith [Real.cos_le_one (2 * Real.pi * x)])
  have : 0 < (meridRadius a - lowEnd) * (meridRadius a - highEnd) := by
    rcases h with h | h
    · exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
    · exact mul_pos (by linarith) (by linarith)
  rw [holeFn]
  linarith

/-! ### The angle along the segment -/

/-- The meridian angle, after `T` turns, of the line parallel to the segment through the place
`u`, constant near whole turns. -/
def parallelAngle (w : ℕ) (a : ℤ) (n : ℕ) (u T : ℝ) : ℝ :=
  turnAngle (endPlace w a n) (u + ⌊T⌋ * braidSlope w a n) +
    Real.smoothTransition (3 * Int.fract T - 1) *
      (turnAngle (endPlace w a n) (u + (⌊T⌋ + 1) * braidSlope w a n) -
        turnAngle (endPlace w a n) (u + ⌊T⌋ * braidSlope w a n))

/-- The meridian angle of the segment after `T` turns, constant near whole turns. -/
def braidAngle (w : ℕ) (a : ℤ) (n : ℕ) (T : ℝ) : ℝ := parallelAngle w a n 0 T

variable {w : ℕ} {a : ℤ} {n : ℕ}

/-- Near a whole turn a parallel is at its crossing angle. -/
theorem parallelAngle_flat {u T : ℝ} {i : ℤ} (h : |T - i| ≤ 1 / 3) :
    parallelAngle w a n u T = turnAngle (endPlace w a n) (u + i * braidSlope w a n) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rcases le_or_gt (i : ℝ) T with hi | hi
  · have hf : ⌊T⌋ = i := Int.floor_eq_iff.2 ⟨hi, by linarith⟩
    rw [parallelAngle, hf, Real.smoothTransition.zero_of_nonpos
      (by rw [Int.fract, hf]; linarith), zero_mul, add_zero]
  · have hf : ⌊T⌋ = i - 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [parallelAngle, hf, Real.smoothTransition.one_of_one_le
      (by rw [Int.fract, hf]; push_cast; linarith), one_mul, Int.cast_sub, Int.cast_one,
      sub_add_cancel, add_sub_cancel]

/-- Near a whole turn the braid is at its crossing angle. -/
theorem braidAngle_flat {T : ℝ} {i : ℤ} (h : |T - i| ≤ 1 / 3) :
    braidAngle w a n T = crossingAngle w a n i := by
  rw [braidAngle, parallelAngle_flat h, zero_add, crossingAngle]

/-- At a whole turn the braid is at its crossing angle. -/
theorem braidAngle_intCast (i : ℤ) : braidAngle w a n i = crossingAngle w a n i :=
  braidAngle_flat (by norm_num)

/-- The angle of a parallel is smooth. -/
theorem contDiff_parallelAngle (u : ℝ) : ContDiff ℝ ∞ (parallelAngle w a n u) := by
  rw [contDiff_iff_contDiffAt]
  intro T
  by_cases hT : Int.fract T = 0
  · have e : (T : ℝ) = ⌊T⌋ := by rw [Int.fract] at hT; linarith
    refine (contDiffAt_const
      (c := turnAngle (endPlace w a n) (u + ⌊T⌋ * braidSlope w a n))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds T (show (0 : ℝ) < 1 / 3 by norm_num)] with S hS
    refine parallelAngle_flat ?_
    rw [← e]
    exact (Metric.mem_ball.1 hS).le
  · set c := turnAngle (endPlace w a n) (u + ⌊T⌋ * braidSlope w a n)
    set c' := turnAngle (endPlace w a n) (u + (⌊T⌋ + 1) * braidSlope w a n)
    have hs : ContDiff ℝ ∞ fun S : ℝ =>
        c + Real.smoothTransition (3 * (S - ⌊T⌋) - 1) * (c' - c) :=
      contDiff_const.add
        ((Real.smoothTransition.contDiff.comp (by fun_prop)).mul contDiff_const)
    refine hs.contDiffAt.congr_of_eventuallyEq ?_
    have h0 : (⌊T⌋ : ℝ) < T := by
      have := (Int.fract_nonneg T).lt_of_ne (Ne.symm hT)
      rw [Int.fract] at this
      linarith
    filter_upwards [Ioo_mem_nhds h0 (Int.lt_floor_add_one T)] with S hS
    rw [parallelAngle, Int.fract, Int.floor_eq_iff.2 ⟨hS.1.le, hS.2⟩]

/-- The angle of the braid is smooth. -/
theorem contDiff_braidAngle : ContDiff ℝ ∞ (braidAngle w a n) := contDiff_parallelAngle 0

/-- Parallel lines through different places keep their order. -/
theorem strictMono_parallelAngle (hw : 0 < w) (hn : 0 < n) (T : ℝ) :
    StrictMono fun u => parallelAngle w a n u T := by
  intro u v huv
  have hmono := strictMono_turnAngle (endPlace_mem (a := a) hw hn).1
  have h0 := hmono (show u + ⌊T⌋ * braidSlope w a n < v + ⌊T⌋ * braidSlope w a n by linarith)
  have h1 := hmono (show u + (⌊T⌋ + 1) * braidSlope w a n < v + (⌊T⌋ + 1) * braidSlope w a n by
    linarith)
  have hb0 := Real.smoothTransition.nonneg (3 * Int.fract T - 1)
  have hb1 := Real.smoothTransition.le_one (3 * Int.fract T - 1)
  simp only [parallelAngle]
  rcases hb0.eq_or_lt with hb | hb
  · rw [← hb]; linarith
  · have := mul_lt_mul_of_pos_left h1 hb
    have := mul_le_mul_of_nonneg_left h0.le (show 0 ≤ 1 - Real.smoothTransition
      (3 * Int.fract T - 1) by linarith)
    linarith

/-- A parallel moved by whole places gains whole turns of angle. -/
theorem parallelAngle_add_int (u T : ℝ) (m : ℤ) :
    parallelAngle w a n (u + m) T = parallelAngle w a n u T + 2 * Real.pi * m := by
  simp only [parallelAngle, add_right_comm u (m : ℝ), turnAngle_add_int]
  ring

/-- A parallel advanced by whole turns is the parallel of the advanced place. -/
theorem parallelAngle_shift (u T : ℝ) (d : ℤ) :
    parallelAngle w a n u (T + d) = parallelAngle w a n (u + d * braidSlope w a n) T := by
  rw [parallelAngle, parallelAngle, Int.floor_add_intCast, Int.fract_add_intCast]
  push_cast
  ring_nf

/-- Parallel lines meet modulo whole turns only when their places differ by whole turns. -/
theorem parallelAngle_eq_iff (hw : 0 < w) (hn : 0 < n) {u v T : ℝ} {m : ℤ} :
    parallelAngle w a n u T = parallelAngle w a n v T + 2 * Real.pi * m ↔ u = v + m := by
  rw [← parallelAngle_add_int]
  exact (strictMono_parallelAngle hw hn T).injective.eq_iff

/-- Two strands over one turn never have the same meridian angle. -/
theorem braidAngle_ne (hw : 0 < w) (hn : 0 < n) {d : ℤ} (hd : d ≠ 0) (hb : d.natAbs ≤ w)
    (T : ℝ) (m : ℤ) : braidAngle w a n (T + d) - braidAngle w a n T ≠ 2 * Real.pi * m := by
  intro h
  rw [braidAngle, braidAngle, parallelAngle_shift] at h
  refine mul_braidSlope_ne_int (a := a) hn hd hb m ?_
  simpa using (parallelAngle_eq_iff hw hn).1 (sub_eq_iff_eq_add'.1 h)

/-- The first crossing is on the near end of the hole. -/
theorem meridRadius_crossingAngle_zero : meridRadius (crossingAngle w a n 0) = lowEnd := by
  rw [meridRadius_eq_lowEnd_iff, crossingAngle_zero, Real.cos_neg, cos_seamAngle]

/-- The last crossing is on the near end of the hole. -/
theorem meridRadius_crossingAngle_last (hw : 0 < w) (hn : 0 < n) :
    meridRadius (crossingAngle w a n w) = lowEnd := by
  rw [meridRadius_eq_lowEnd_iff, crossingAngle_last hw hn, mul_comm (2 * Real.pi),
    Real.cos_add_int_mul_two_pi, cos_seamAngle]

/-- The radius at an inner crossing is off the interval of the right hole. -/
theorem meridRadius_crossingAngle (hn : 0 < n) {i : ℕ} (h0 : 0 < i) (hi : i < w) :
    meridRadius (crossingAngle w a n i) < lowEnd ∨
      highEnd < meridRadius (crossingAngle w a n i) := by
  by_cases h : residue a n i < residue a n w
  · exact Or.inr (one_lt_outerRadius ((crossingAngle_spec hn h0 hi).1 h) 0).1
  · exact Or.inl (outerRadius_lt_one ((crossingAngle_spec hn h0 hi).2 h) 0).1

/-- Off its ends the segment misses the right hole. -/
theorem holeFn_braidAngle_pos (hw : 0 < w) (hn : 0 < n) {T : ℝ} (h0 : 0 < T) (h1 : T < w) :
    0 < holeFn (braidAngle w a n T) T := by
  set i := round T with hidef
  obtain ⟨r1, r2⟩ := abs_le.1 (abs_sub_round T)
  rw [← hidef] at r1 r2
  rcases le_or_gt |T - (i : ℝ)| (1 / 3) with h | h
  swap
  · refine holeFn_pos_of_cos_nonpos ?_
    rw [show 2 * Real.pi * T = 2 * Real.pi * (T - i) + i * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi, ← Real.cos_abs]
    have hpi := Real.pi_pos
    rw [abs_mul, abs_of_pos Real.two_pi_pos]
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
    · have := mul_le_mul_of_nonneg_left h.le Real.two_pi_pos.le
      linarith
    · have := mul_le_mul_of_nonneg_left (abs_le.2 ⟨r1, r2⟩) Real.two_pi_pos.le
      linarith
  rw [braidAngle_flat h]
  obtain ⟨a1, a2⟩ := abs_le.1 h
  have hi0 : 0 ≤ i := by
    have : (((-1 : ℤ) : ℝ)) < i := by push_cast; linarith
    have : (-1 : ℤ) < i := by exact_mod_cast this
    omega
  obtain ⟨j, hij⟩ := Int.eq_ofNat_of_zero_le hi0
  rw [hij] at h a1 a2 ⊢
  push_cast at a1 a2
  have hjw : j ≤ w := by
    have : (j : ℝ) < ((w + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have hsq : meridRadius (crossingAngle w a n j) = lowEnd →
      0 < holeFn (crossingAngle w a n j) T := fun hR => by
    rw [holeFn_seam hR]
    have := lowEnd_bounds.1
    have := highEnd_bounds.1
    have hs : Real.sin (Real.pi * T) ≠ 0 := by
      intro hsin
      obtain ⟨l, hl⟩ := Real.sin_eq_zero_iff.1 hsin
      have hl' : (l : ℝ) = T := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
      have hlj : l = j := by
        have hlt : |((l - j : ℤ) : ℝ)| < 1 := by
          rw [abs_lt]; push_cast; constructor <;> linarith
        have : |l - (j : ℤ)| < 1 := by exact_mod_cast hlt
        rw [abs_lt] at this
        omega
      rw [hlj, Int.cast_natCast] at hl'
      rcases Nat.eq_zero_or_pos j with hj | hj
      · rw [hj, Nat.cast_zero] at hl'; linarith
      · rcases hjw.lt_or_eq with hj' | hj'
        · rcases meridRadius_crossingAngle (a := a) hn hj hj' with hb | hb
          · linarith
          · linarith [lowEnd_bounds.2, highEnd_bounds.1]
        · rw [hj'] at hl'; linarith
    have := sq_pos_iff.2 hs
    positivity
  rcases Nat.eq_zero_or_pos j with hj | hj
  · exact hsq (by rw [hj]; exact meridRadius_crossingAngle_zero)
  rcases hjw.lt_or_eq with hj' | hj'
  · exact holeFn_pos_of_radius (meridRadius_crossingAngle hn hj hj') T
  · exact hsq (by rw [hj']; exact meridRadius_crossingAngle_last hw hn)

/-! ### The closed curve -/

/-- The turns since the last passage over the tunnel. -/
def braidPlace (w : ℕ) (T : ℝ) : ℝ := T - w * ⌊T / w⌋

/-- The place along the braid is in one period. -/
theorem braidPlace_mem (hw : 0 < w) (T : ℝ) : 0 ≤ braidPlace w T ∧ braidPlace w T < w := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have h1 := (le_div_iff₀ hw').1 (Int.floor_le (T / w))
  have h2 := (div_lt_iff₀ hw').1 (Int.lt_floor_add_one (T / w))
  unfold braidPlace
  constructor <;> linarith

/-- The place along the braid in a given period. -/
theorem braidPlace_eq (hw : 0 < w) {T : ℝ} {k : ℤ} (h0 : (w : ℝ) * k ≤ T)
    (h1 : T < w * (k + 1)) : braidPlace w T = T - w * k := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  rw [braidPlace, Int.floor_eq_iff.2 (⟨(le_div_iff₀ hw').2 (by linarith),
    (div_lt_iff₀ hw').2 (by linarith)⟩ : (k : ℝ) ≤ T / w ∧ T / w < k + 1)]

/-- The height and the coordinate along the axis of the curve after `T` turns. -/
def braidVector (w : ℕ) (a : ℤ) (n : ℕ) (T : ℝ) : ℝ × ℝ :=
  (surfaceHeight (braidAngle w a n (braidPlace w T)) (braidPlace w T),
    axial (braidAngle w a n (braidPlace w T)))

/-- The same vector near the passage over the tunnel. -/
def seamVector (T : ℝ) : ℝ × ℝ :=
  (-Real.sin seamAngle * √(heightFactor seamAngle T) *
      √(2 * (lowEnd + highEnd) * lowEnd) * Real.sin (Real.pi * T), axial seamAngle)

/-- The seam crossing is smooth. -/
theorem contDiff_seamVector : ContDiff ℝ ∞ seamVector :=
  (((contDiff_const.mul (contDiff_sqrt_heightFactor.comp
    (contDiff_const.prodMk contDiff_id))).mul contDiff_const).mul
      (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))).prodMk contDiff_const

/-- The height along the near end of the right hole. -/
theorem surfaceHeight_seam {b : ℝ} (hb : Real.cos b = seamCos) (x : ℝ) :
    surfaceHeight b x = Real.sin b * √(heightFactor seamAngle x) *
      √(2 * (lowEnd + highEnd) * lowEnd) * |Real.sin (Real.pi * x)| := by
  rw [surfaceHeight, holeFn_seam ((meridRadius_eq_lowEnd_iff b).2 hb),
    heightFactor_congr (hb.trans cos_seamAngle.symm),
    Real.sqrt_mul (by have := lowEnd_bounds.1; have := highEnd_bounds.1; positivity),
    Real.sqrt_sq_eq_abs]
  ring

/-- Near the ends of a period the braid is the seam crossing. -/
theorem braidVector_seam (hw : 0 < w) (hn : 0 < n) {T : ℝ} {k : ℤ}
    (h : |T - w * k| < 1 / 3) : braidVector w a n T = seamVector (T - w * k) := by
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  have hpi := Real.pi_pos
  rcases le_or_gt 0 (T - w * (k : ℝ)) with hs | hs
  · have hp := braidPlace_eq hw (show (w : ℝ) * k ≤ T by linarith)
      (show T < w * (k + 1) by linarith)
    set x := T - w * (k : ℝ)
    rw [braidVector, hp, braidAngle_flat (i := 0) (by
      rw [Int.cast_zero, sub_zero, abs_of_nonneg hs]; linarith), crossingAngle_zero,
      surfaceHeight_seam (by rw [Real.cos_neg, cos_seamAngle]), seamVector,
      axial_congr (Real.cos_neg seamAngle), Real.sin_neg,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le hs)
        (mul_le_of_le_one_right hpi.le (by linarith)))]
  · have hp := braidPlace_eq hw (T := T) (k := k - 1) (by push_cast; linarith)
      (by push_cast; linarith)
    set x := T - w * (k : ℝ) with hx
    have e : T - (w : ℝ) * (k - 1 : ℤ) = x + ((w : ℤ) : ℝ) := by rw [hx]; push_cast; ring
    have hc : Real.cos (seamAngle + 2 * Real.pi * longitudeTurns w a n) = seamCos := by
      rw [mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi, cos_seamAngle]
    rw [braidVector, hp, e, braidAngle_flat (i := (w : ℤ)) (by
      rw [add_sub_cancel_right, abs_of_neg hs]; linarith), crossingAngle_last hw hn,
      surfaceHeight_add_intCast, surfaceHeight_seam hc, seamVector,
      axial_congr (hc.trans cos_seamAngle.symm), mul_comm (2 * Real.pi),
      Real.sin_add_int_mul_two_pi,
      abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le
        (mul_nonpos_of_nonneg_of_nonpos hpi.le hs.le) (by nlinarith))]
    congr 1
    ring

/-- The braid is smooth. -/
theorem contDiff_braidVector (hw : 0 < w) (hn : 0 < n) : ContDiff ℝ ∞ (braidVector w a n) := by
  rw [contDiff_iff_contDiffAt]
  intro T
  obtain ⟨h0, h1⟩ := braidPlace_mem hw T
  set k := ⌊T / (w : ℝ)⌋
  have hT : braidPlace w T = T - w * k := rfl
  rcases h0.eq_or_lt with h | h
  · refine (contDiff_seamVector.comp (contDiff_id.sub (contDiff_const (c := (w : ℝ) * k))))
      |>.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds T (show (0 : ℝ) < 1 / 3 by norm_num)] with S hS
    refine braidVector_seam hw hn ?_
    have hST := Metric.mem_ball.1 hS
    rw [Real.dist_eq] at hST
    rwa [show T = (w : ℝ) * k by linarith] at hST
  · have hx : ContDiff ℝ ∞ fun S : ℝ => S - w * k := contDiff_id.sub contDiff_const
    have hA : ContDiff ℝ ∞ fun S : ℝ => braidAngle w a n (S - w * k) :=
      contDiff_braidAngle.comp hx
    have hpos : 0 < holeFn (braidAngle w a n (T - w * k)) (T - w * k) :=
      holeFn_braidAngle_pos hw hn (hT ▸ h) (hT ▸ h1)
    have hV : ContDiffAt ℝ ∞ (fun S => (surfaceHeight (braidAngle w a n (S - w * k)) (S - w * k),
        axial (braidAngle w a n (S - w * k)))) T :=
      ((contDiffAt_surfaceHeight (p := (braidAngle w a n (T - w * k), T - w * k)) hpos).comp
        (f := fun S => (braidAngle w a n (S - w * k), S - w * k)) T
        (hA.prodMk hx).contDiffAt).prodMk (contDiff_axial.comp hA).contDiffAt
    refine hV.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (w : ℝ) * k < T by linarith)
      (show T < w * (k + 1) by linarith)] with S hS
    rw [braidVector, braidPlace_eq hw hS.1.le hS.2]

/-- The braid repeats after a period. -/
theorem braidVector_add_period (hw : 0 < w) (T : ℝ) (k : ℤ) :
    braidVector w a n (T + w * k) = braidVector w a n T := by
  have hw' : (w : ℝ) ≠ 0 := by positivity
  have : braidPlace w (T + w * k) = braidPlace w T := by
    rw [braidPlace, braidPlace, add_div, mul_div_cancel_left₀ _ hw', Int.floor_add_intCast]
    push_cast
    ring
  rw [braidVector, braidVector, this]

/-- Distinct strands of the braid do not meet. -/
theorem braidVector_ne (hw : 0 < w) (hn : 0 < n) (T : ℝ) {j : ℕ} (h0 : 0 < j) (h1 : j < w) :
    braidVector w a n (T + j) ≠ braidVector w a n T := by
  intro h
  obtain ⟨p0, p1⟩ := braidPlace_mem hw T
  obtain ⟨q0, q1⟩ := braidPlace_mem hw (T + j)
  obtain ⟨d, hd⟩ : ∃ d : ℤ, braidPlace w (T + j) = braidPlace w T + d :=
    ⟨j + w * (⌊T / (w : ℝ)⌋ - ⌊(T + j) / (w : ℝ)⌋), by simp only [braidPlace]; push_cast; ring⟩
  set P := braidPlace w T with hP
  have hdw : d.natAbs ≤ w := by
    have e1 : (d : ℝ) < ((w : ℤ) : ℝ) := by push_cast; linarith
    have e2 : ((-w : ℤ) : ℝ) < d := by push_cast; linarith
    have : d < (w : ℤ) := by exact_mod_cast e1
    have : (-w : ℤ) < d := by exact_mod_cast e2
    omega
  have hd0 : d ≠ 0 := by
    rintro rfl
    have hjw : ((j : ℤ) : ℝ) = ((w * (⌊(T + j) / (w : ℝ)⌋ - ⌊T / (w : ℝ)⌋) : ℤ) : ℝ) := by
      simp only [hP, braidPlace] at hd
      push_cast at hd ⊢
      linarith
    have hdvd : (w : ℤ) ∣ (j : ℤ) := ⟨_, by exact_mod_cast hjw⟩
    have := Nat.le_of_dvd h0 (Int.natCast_dvd_natCast.1 hdvd)
    omega
  rw [braidVector, braidVector, hd, ← hP, Prod.ext_iff] at h
  obtain ⟨hh, hax⟩ := h
  simp only at hh hax
  have hc := cos_eq_of_axial_eq hax
  rw [surfaceHeight_add_intCast, surfaceHeight, surfaceHeight, heightFactor_congr hc,
    holeFn_congr hc] at hh
  have hpos : 0 < holeFn (braidAngle w a n P) P := by
    rcases p0.eq_or_lt with hp | hp
    · have := holeFn_braidAngle_pos (a := a) hw hn
        (show 0 < P + d by
          rw [← hd]
          refine q0.lt_of_ne fun hq => hd0 ?_
          rw [hd, ← hp, zero_add] at hq
          exact_mod_cast hq.symm) (hd ▸ q1)
      rwa [holeFn_add_intCast, holeFn_congr hc] at this
    · exact holeFn_braidAngle_pos hw hn hp p1
  have hne := mul_ne_zero (Real.sqrt_pos.2 (heightFactor_pos (braidAngle w a n P) P)).ne'
    (Real.sqrt_pos.2 hpos).ne'
  rw [mul_assoc, mul_assoc] at hh
  obtain ⟨m, hm⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
    (Real.Angle.cos_sin_inj hc (mul_right_cancel₀ hne hh))
  exact braidAngle_ne hw hn hd0 hdw P m hm

/-- The knot of the one bridge braid. -/
def braidKnot (hw : 0 < w) (hn : 0 < n) (a : ℤ) : Knot.Link (𝓡 3) S3 1 :=
  windingKnot w hw (fun t => braidVector w a n (w * t / (2 * Real.pi)))
    ((contDiff_braidVector hw hn).comp ((contDiff_const.mul contDiff_id).div_const _))
    (fun t => by
      beta_reduce
      rw [show (w : ℝ) * (t + 2 * Real.pi) / (2 * Real.pi) =
          w * t / (2 * Real.pi) + w * ((1 : ℤ) : ℝ) by push_cast; field_simp,
        braidVector_add_period hw])
    (fun t j h0 h1 => by
      rw [show (w : ℝ) * (t + j * (2 * Real.pi / w)) / (2 * Real.pi) =
          w * t / (2 * Real.pi) + j by field_simp]
      exact braidVector_ne hw hn _ h0 h1)

/-- The knot at a parameter, by angle and turn. -/
theorem braidKnot_apply (hw : 0 < w) (hn : 0 < n) (t : ℝ) :
    braidKnot hw hn a 0 t =
      surfacePoint (braidAngle w a n (braidPlace w (w * t / (2 * Real.pi))))
        (braidPlace w (w * t / (2 * Real.pi))) := by
  refine Subtype.ext ?_
  show windingPoint w (braidVector w a n (w * t / (2 * Real.pi))) t = surfaceUnit _ _
  rw [surfaceUnit_eq_doubledPoint, windingPoint, braidVector, doubledPoint, doubledPoint,
    doubledVec, doubledVec]
  have e : 2 * (Real.pi * braidPlace w (w * t / (2 * Real.pi))) =
      2 * ((w : ℝ) * t / 2) + ((-(w * ⌊(w * t / (2 * Real.pi)) / (w : ℝ)⌋) : ℤ) : ℝ) *
        (2 * Real.pi) := by
    rw [braidPlace]
    push_cast
    field_simp
    ring
  rw [e, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- **The knot is the segment closed over the tunnel.** -/
theorem braidKnot_eq (hw : 0 < w) (hn : 0 < n) {T : ℝ} (h0 : 0 ≤ T) (h1 : T ≤ w) :
    braidKnot hw hn a 0 (2 * Real.pi * T / w) = surfacePoint (braidAngle w a n T) T := by
  have hw' : (w : ℝ) ≠ 0 := by positivity
  rw [braidKnot_apply, show (w : ℝ) * (2 * Real.pi * T / w) / (2 * Real.pi) = T by field_simp]
  rcases h1.lt_or_eq with h1 | rfl
  · rw [braidPlace_eq hw (k := 0) (by simpa using h0) (by simpa using h1)]
    simp
  · rw [braidPlace_eq hw (k := 1) (by simp) (by push_cast; linarith [(Nat.cast_pos (α := ℝ)).2 hw]),
      Int.cast_one, mul_one, sub_self]
    have e0 : braidAngle w a n 0 = -seamAngle := by
      simpa [crossingAngle_zero] using braidAngle_intCast (w := w) (a := a) (n := n) 0
    have ew : braidAngle w a n (w : ℝ) = seamAngle + 2 * Real.pi * longitudeTurns w a n := by
      simpa [crossingAngle_last hw hn] using braidAngle_intCast (w := w) (a := a) (n := n) w
    have hcw : Real.cos (braidAngle w a n (w : ℝ)) = seamCos := by
      rw [ew, mul_comm (2 * Real.pi), Real.cos_add_int_mul_two_pi, cos_seamAngle]
    have hc0 : Real.cos (braidAngle w a n 0) = seamCos := by
      rw [e0, Real.cos_neg, cos_seamAngle]
    refine surfacePoint_eq_iff.2 ⟨?_, hc0.trans hcw.symm, -(w : ℤ), by push_cast; ring⟩
    rw [surfaceHeight_seam hc0, surfaceHeight_seam hcw,
      show Real.pi * (w : ℝ) = ((w : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi, mul_zero, Real.sin_zero, abs_zero, mul_zero, mul_zero]

/-- The braid is off the hole or on its near end. -/
theorem braidAngle_side (hw : 0 < w) (hn : 0 < n) {T : ℝ} (h0 : 0 ≤ T) (h1 : T < w) :
    0 < holeFn (braidAngle w a n T) T ∨ meridRadius (braidAngle w a n T) = lowEnd := by
  rcases h0.eq_or_lt with rfl | h
  · right
    rw [braidAngle_flat (i := 0) (by norm_num)]
    exact meridRadius_crossingAngle_zero
  · exact Or.inl (holeFn_braidAngle_pos hw hn h h1)

/-- **The knot lies on both sides.** -/
theorem braidKnot_mem (hw : 0 < w) (hn : 0 < n) (t : ℝ) :
    braidKnot hw hn a 0 t ∈ sideOne ∧ braidKnot hw hn a 0 t ∈ sideTwo := by
  obtain ⟨h0, h1⟩ := braidPlace_mem hw (w * t / (2 * Real.pi))
  have hs := braidAngle_side (a := a) hw hn h0 h1
  rw [braidKnot_apply]
  refine ⟨surfacePoint_mem_sideOne ?_, surfacePoint_mem_sideTwo hs⟩
  rcases hs with hs | hs
  · exact hs.le
  · rw [holeFn_seam hs]
    have := lowEnd_bounds.1
    have := highEnd_bounds.1
    positivity

/-- The knot lies on the common boundary of the sides. -/
theorem braidKnot_mem_frontier (hw : 0 < w) (hn : 0 < n) (t : ℝ) :
    braidKnot hw hn a 0 t ∈ frontier sideOne :=
  isSmoothHeegaardSplitting_sides.inter_eq_frontier_fst ▸ braidKnot_mem hw hn t

end FloerLinks.Greene.SolidTorusBraid

end
