/-
Rings that meet the sheet of a plat below the plane in two points.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.CuffMeridian

/-!
# Rings round the lower part of a plat

Below the plane the sheet between the caps is the plane `x = -1`. For two points of that plane there
is a ring of small width that meets the plane in them only. The cuffs at the feet are such rings.

## Main results

* `Canon.PlatModel.isSpaceKnot_ring`: the rings are framed circles.
* `Canon.PlatModel.footPoint_of_axialCoord_eq`: where they meet the plane `x = -1`.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

/-! ### Circles round the caps in coordinates -/

/-- The first coordinate of the straightened point at the angle `φ` and the distance `r` from the
`y`-axis. -/
def axialCoord (φ r : ℝ) : ℝ := verticalStretch (r * sin φ) * (r * cos φ)

theorem contDiff_axialCoord (φ : ℝ) : ContDiff ℝ ∞ (axialCoord φ) :=
  (contDiff_verticalStretch.comp (contDiff_id.mul contDiff_const)).mul
    (contDiff_id.mul contDiff_const)

theorem straighten_axialPoint (φ r y : ℝ) :
    straighten (axialPoint φ r y) = !₂[axialCoord φ r, y, r * sin φ] := by
  ext i
  fin_cases i <;> simp [axialPoint, axialCoord, straighten_apply]

/-- The framing of a cuff in coordinates. -/
theorem tangentMap_straighten_axialPoint (φ r y a b : ℝ) :
    tangentMap (𝓡 3) (𝓡 3) straighten (spaceFramedPoint (axialPoint φ r y) (axialPoint φ a b)) =
      spaceFramedPoint !₂[axialCoord φ r, y, r * sin φ]
        !₂[a * deriv (axialCoord φ) r, b, a * sin φ] := by
  have hl : HasDerivAt (fun τ : ℝ => axialPoint φ (r + τ * a) (y + τ * b)) (axialPoint φ a b) 0 :=
    LineKink.hasDerivAt_of_coords fun j => by
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add r
      have h2 := ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add y
      fin_cases j
      · simpa [axialPoint] using h1.mul_const (cos φ)
      · simpa [axialPoint] using h2
      · simpa [axialPoint] using h1.mul_const (sin φ)
  have h1 := (straighten.contDiff.differentiable (by simp)
    (axialPoint φ (r + 0 * a) (y + 0 * b))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h2 : HasDerivAt (fun τ : ℝ => straighten (axialPoint φ (r + τ * a) (y + τ * b)))
      !₂[a * deriv (axialCoord φ) r, b, a * sin φ] 0 := by
    simp only [straighten_axialPoint]
    have h3 := ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add r
    have h4 := ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add y
    have h5 : HasDerivAt (axialCoord φ) (deriv (axialCoord φ) r) (r + id (0 : ℝ) * a) := by
      simpa using ((contDiff_axialCoord φ).differentiable (by simp) r).hasDerivAt
    refine LineKink.hasDerivAt_of_coords fun j => ?_
    fin_cases j
    · simpa [mul_comm a, comp_def] using h5.comp (0 : ℝ) h3
    · simpa using h4
    · simpa using h3.mul_const (sin φ)
  have h3 := h1.unique h2
  rw [zero_mul, zero_mul, add_zero, add_zero] at h3
  refine Bundle.TotalSpace.ext (straighten_axialPoint φ r y) (heq_of_eq ?_)
  rw [← h3]
  show mfderiv (𝓡 3) (𝓡 3) straighten (axialPoint φ r y) (axialPoint φ a b) = _
  rw [mfderiv_eq_fderiv]
  rfl

/-- Near the plane the straightened sheet is vertical. -/
theorem sq_axialCoord_sub_one_mul {φ r : ℝ} (h : |r * sin φ| ≤ 1 / 4) :
    (axialCoord φ r ^ 2 - 1) * (1 - (r * sin φ) ^ 2) = r ^ 2 - 1 := by
  rw [axialCoord, mul_pow]
  linear_combination (r * cos φ) ^ 2 * verticalStretch_sq h + r ^ 2 * sin_sq_add_cos_sq φ

theorem deriv_axialCoord_ne_zero {φ r : ℝ} (h : |r * sin φ| < 1 / 4) (hr : r ≠ 0)
    (hφ : cos φ ≠ 0) : deriv (axialCoord φ) r ≠ 0 := fun h0 => by
  have hX := ((contDiff_axialCoord φ).differentiable (by simp) r).hasDerivAt
  rw [h0] at hX
  have h1 := (((hX.pow 2).sub_const 1).mul
    ((((hasDerivAt_id r).mul_const (sin φ)).pow 2).const_sub 1)).sub
      (((hasDerivAt_id r).pow 2).sub_const 1)
  have h2 : (fun r : ℝ => (axialCoord φ r ^ 2 - 1) * (1 - (r * sin φ) ^ 2) - (r ^ 2 - 1)) =ᶠ[nhds r]
      fun _ => 0 := by
    have hc : Continuous fun r : ℝ => |r * sin φ| := by fun_prop
    filter_upwards [hc.continuousAt.eventually_lt continuousAt_const h] with r' hr'
    rw [sq_axialCoord_sub_one_mul hr'.le, sub_self]
  have h3 := (h1.congr_of_eventuallyEq (f₁ := fun _ => 0) h2.symm).unique
    (hasDerivAt_const r (0 : ℝ))
  have h4 := sq_axialCoord_sub_one_mul h.le
  have h5 : (axialCoord φ r ^ 2 - 1) * sin φ ^ 2 + 1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hr
    simp only [id, Nat.cast_ofNat, Pi.pow_apply] at h3
    ring_nf at h3 ⊢
    linarith
  have h6 : cos φ ^ 2 = 0 := by
    linear_combination (1 - (r * sin φ) ^ 2) * h5 - sin φ ^ 2 * h4 + sin_sq_add_cos_sq φ
  exact hφ (pow_eq_zero_iff two_ne_zero |>.1 h6)

/-! ### Rings round the lower part -/

theorem sin_foot : sin (π + 1 / 16) < 0 ∧ -(1 / 16) < sin (π + 1 / 16) := by
  have h : sin (π + 1 / 16) = -sin (1 / 16) := by rw [add_comm, sin_add_pi]
  rw [h]
  exact ⟨neg_neg_of_pos (sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [pi_gt_three])),
    neg_lt_neg (sin_lt (by norm_num))⟩

theorem cos_foot : cos (π + 1 / 16) < 0 := by
  rw [add_comm, cos_add_pi]
  exact neg_neg_of_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_gt_three], by linarith [pi_gt_three]⟩)

theorem abs_mul_sin_foot_lt {r : ℝ} (hr : |r - 1| ≤ 1 / 100) : |r * sin (π + 1 / 16)| < 1 / 4 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  obtain ⟨h3, h4⟩ := sin_foot
  exact abs_lt.2 ⟨by nlinarith, by nlinarith⟩

theorem axialCoord_foot_neg {r : ℝ} (hr : |r - 1| ≤ 1 / 100) : axialCoord (π + 1 / 16) r < 0 :=
  mul_neg_of_pos_of_neg (verticalStretch_pos _)
    (mul_neg_of_pos_of_neg (by linarith [(abs_le.1 hr).1]) cos_foot)

/-- The first coordinate is injective near the feet. -/
theorem eq_of_axialCoord_foot_eq {r r' : ℝ} (hr : |r - 1| ≤ 1 / 100) (hr' : |r' - 1| ≤ 1 / 100)
    (h : axialCoord (π + 1 / 16) r = axialCoord (π + 1 / 16) r') : r = r' := by
  have h1 := sq_axialCoord_sub_one_mul (abs_mul_sin_foot_lt hr).le
  have h2 := sq_axialCoord_sub_one_mul (abs_mul_sin_foot_lt hr').le
  rw [← h] at h2
  obtain ⟨h3, h4⟩ := sin_foot
  have h5 : (r - r') * ((r + r') * (1 + (axialCoord (π + 1 / 16) r ^ 2 - 1) *
      sin (π + 1 / 16) ^ 2)) = 0 := by linear_combination h2 - h1
  refine sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right (mul_pos ?_ ?_).ne')
  · linarith [(abs_le.1 hr).1, (abs_le.1 hr').1]
  · nlinarith [mul_nonneg (sq_nonneg (axialCoord (π + 1 / 16) r)) (sq_nonneg (sin (π + 1 / 16)))]

/-- The ring of width `1 / 50` that meets the plane `x = -1` in the points `p` and `q`. -/
def footPoint (p q : ℝ × ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[axialCoord (π + 1 / 16) (1 + 1 / 100 * cos (2 * π * t)),
    (1 + sin (2 * π * t)) / 2 * p.1 + (1 - sin (2 * π * t)) / 2 * q.1,
    (1 + sin (2 * π * t)) / 2 * p.2 + (1 - sin (2 * π * t)) / 2 * q.2 +
      1 / 100 * cos (2 * π * t) * sin (π + 1 / 16)]

/-- The radial framing of that ring. -/
def ringFrame (p q : ℝ × ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[cos (2 * π * t) * deriv (axialCoord (π + 1 / 16)) (1 + 1 / 100 * cos (2 * π * t)),
    50 * sin (2 * π * t) * (p.1 - q.1),
    50 * sin (2 * π * t) * (p.2 - q.2) + cos (2 * π * t) * sin (π + 1 / 16)]

theorem contDiff_footPoint {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : F → ℝ × ℝ}
    {t : F → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun u => footPoint (p u) (q u) (t u) := contDiff_euclidean.2 fun i => by
  fin_cases i
  · exact (contDiff_axialCoord _).comp (f := fun u => 1 + 1 / 100 * cos (2 * π * t u)) (by fun_prop)
  all_goals
    simp [footPoint]
    fun_prop

theorem contDiff_ringFrame {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {p q : F → ℝ × ℝ}
    {t : F → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (ht : ContDiff ℝ ∞ t) :
    ContDiff ℝ ∞ fun u => ringFrame (p u) (q u) (t u) := contDiff_euclidean.2 fun i => by
  fin_cases i
  · exact ContDiff.mul (f := fun u => cos (2 * π * t u)) (by fun_prop)
      ((contDiff_infty_iff_deriv.1 (contDiff_axialCoord _)).2.comp
        (f := fun u => 1 + 1 / 100 * cos (2 * π * t u)) (by fun_prop))
  all_goals
    simp [ringFrame]
    fun_prop

theorem abs_ring_radius (t : ℝ) : |1 + 1 / 100 * cos (2 * π * t) - 1| ≤ 1 / 100 := by
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num)]
  linarith [abs_cos_le_one (2 * π * t)]

theorem isSpaceKnot_ring {p q : ℝ × ℝ} (h : p ≠ q) :
    IsSpaceKnot (footPoint p q) (ringFrame p q) where
  smooth := contDiff_footPoint contDiff_const contDiff_const contDiff_id
  smooth_framing := contDiff_ringFrame contDiff_const contDiff_const contDiff_id
  periodic t := by
    have h1 : 2 * π * (t + 1) = 2 * π * t + 2 * π := by ring
    simp only [footPoint, ringFrame, h1, cos_add_two_pi, sin_add_two_pi, and_self]
  injective s t e := by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    simp only [footPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    have hc : cos (2 * π * s) = cos (2 * π * t) := by
      linarith [eq_of_axialCoord_foot_eq (abs_ring_radius s) (abs_ring_radius t) h0]
    rw [hc] at h2
    refine FourPuncturedSphere.exists_int_of_cos_eq_sin_eq hc ?_
    by_contra hs
    have hs' : sin (2 * π * s) - sin (2 * π * t) ≠ 0 := sub_ne_zero.2 hs
    refine h (Prod.ext ?_ ?_)
    · exact sub_eq_zero.1 ((mul_eq_zero.1 (show (sin (2 * π * s) - sin (2 * π * t)) *
        (p.1 - q.1) = 0 by linear_combination 2 * h1)).resolve_left hs')
    · exact sub_eq_zero.1 ((mul_eq_zero.1 (show (sin (2 * π * s) - sin (2 * π * t)) *
        (p.2 - q.2) = 0 by linear_combination 2 * h2)).resolve_left hs')
  independent t := by
    set X' := deriv (axialCoord (π + 1 / 16)) (1 + 1 / 100 * cos (2 * π * t)) with hX'
    have hr := abs_ring_radius t
    have hX0 : X' ≠ 0 := deriv_axialCoord_ne_zero (abs_mul_sin_foot_lt hr)
      (by linarith [(abs_le.1 hr).1] : (0 : ℝ) < _).ne' cos_foot.ne
    have hθ : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * π)
    have hs := hθ.sin
    have hc := hθ.cos
    have hd : HasDerivAt (footPoint p q)
        !₂[X' * (1 / 100 * (-sin (2 * π * t) * (2 * π))), π * cos (2 * π * t) * (p.1 - q.1),
          π * cos (2 * π * t) * (p.2 - q.2) +
            1 / 100 * (-sin (2 * π * t) * (2 * π)) * sin (π + 1 / 16)] t := by
      refine LineKink.hasDerivAt_of_coords fun j => ?_
      fin_cases j
      · exact (((contDiff_axialCoord _).differentiable (by simp) _).hasDerivAt.comp t
          ((hc.const_mul (1 / 100)).const_add 1) :)
      · refine ((((hs.const_add 1).div_const 2).mul_const p.1).add
          (((hs.const_sub 1).div_const 2).mul_const q.1)).congr_deriv ?_
        simp
        ring
      · refine (((((hs.const_add 1).div_const 2).mul_const p.2).add
          (((hs.const_sub 1).div_const 2).mul_const q.2)).add
            ((hc.const_mul (1 / 100)).mul_const (sin (π + 1 / 16)))).congr_deriv ?_
        simp
        ring
    rw [hd.deriv]
    have h1 := sin_sq_add_cos_sq (2 * π * t)
    by_cases h0 : p.1 = q.1
    · refine linearIndependent_pair_of_minor 0 2 ?_
      have h2 : p.2 - q.2 ≠ 0 := sub_ne_zero.2 fun h3 => h (Prod.ext h0 h3)
      have h4 : -π * X' * (p.2 - q.2) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.2 pi_ne_zero) hX0) h2
      refine ne_of_eq_of_ne ?_ h4
      simp only [ringFrame, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val, ← hX']
      linear_combination (-π * X' * (p.2 - q.2)) * h1
    · refine linearIndependent_pair_of_minor 0 1 ?_
      have h4 : -π * X' * (p.1 - q.1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (neg_ne_zero.2 pi_ne_zero) hX0) (sub_ne_zero.2 h0)
      refine ne_of_eq_of_ne ?_ h4
      simp only [ringFrame, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, ← hX']
      linear_combination (-π * X' * (p.1 - q.1)) * h1

/-- A ring meets the plane `x = -1` in two points only. -/
theorem footPoint_of_axialCoord_eq {p q : ℝ × ℝ} {t : ℝ} (h : footPoint p q t 0 = -1) :
    footPoint p q t = !₂[-1, p.1, p.2] ∨ footPoint p q t = !₂[-1, q.1, q.2] := by
  have h0 : axialCoord (π + 1 / 16) (1 + 1 / 100 * cos (2 * π * t)) = -1 := h
  have h1 := sq_axialCoord_sub_one_mul (abs_mul_sin_foot_lt (abs_ring_radius t)).le
  rw [h0] at h1
  have hc : cos (2 * π * t) = 0 := by
    have h2 := neg_one_le_cos (2 * π * t)
    refine (mul_eq_zero.1 (show cos (2 * π * t) * (2 + 1 / 100 * cos (2 * π * t)) = 0 by
      linear_combination -100 * h1)).resolve_right ?_
    linarith
  have hs := sin_sq_add_cos_sq (2 * π * t)
  rw [hc, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at hs
  refine hs.imp (fun hs => ?_) fun hs => ?_ <;> ext i <;> fin_cases i
  · exact h0
  · simp [footPoint, hs]
  · simp [footPoint, hs, hc]
  · exact h0
  · simp [footPoint, hs]
  · simp [footPoint, hs, hc]

/-- The rings between the outline and the lower arc are below the plane. -/
theorem footPoint_two_neg {p q : ℝ × ℝ} (hp : p.2 = sin (π + 1 / 16)) (hq : q.2 ≤ sin (π + 1 / 16))
    (t : ℝ) : footPoint p q t 2 < 0 := by
  show (1 + sin (2 * π * t)) / 2 * p.2 + (1 - sin (2 * π * t)) / 2 * q.2 +
      1 / 100 * cos (2 * π * t) * sin (π + 1 / 16) < 0
  rw [hp]
  have h1 := mul_le_mul_of_nonneg_left hq
    (by linarith [sin_le_one (2 * π * t)] : 0 ≤ (1 - sin (2 * π * t)) / 2)
  nlinarith [sin_foot.1, neg_one_le_cos (2 * π * t)]

end Canon.PlatModel
