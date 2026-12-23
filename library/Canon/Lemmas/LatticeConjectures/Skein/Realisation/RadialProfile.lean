/-
A radial profile that opens a hole.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A radial profile that opens a hole

The function `pushWeight` falls from `1` at `0` to `0` at `2`, stays `0` afterwards and has a
derivative above `-1`. So for `0 ≤ c ≤ 1` the map `r ↦ r + c * pushWeight r` is an increasing
smooth function of the radius which is the identity from `2` on; for `c = 1` it carries the
positive radii onto radii above `1`. It is the profile of the isotopies that push the complement
of the axis of a slab, and of the centre of a ball, towards their boundary.

## Main definitions and results

* `LatticeConjectures.Skein.pushWeight`.
* `LatticeConjectures.Skein.strictMono_add_pushWeight`.
* `LatticeConjectures.Skein.one_lt_add_pushWeight`.
-/

open Real
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

/-- The weight `exp (1 / 2) * exp (-1 / (2 - r))` for `r < 2`, and `0` from `2` on. -/
def pushWeight (r : ℝ) : ℝ :=
  exp (1 / 2) * expNegInvGlue (2 - r)

/-- The weight is smooth. -/
theorem contDiff_pushWeight : ContDiff ℝ ∞ pushWeight :=
  contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The weight is not negative. -/
theorem pushWeight_nonneg (r : ℝ) : 0 ≤ pushWeight r :=
  mul_nonneg (exp_pos _).le (expNegInvGlue.nonneg _)

/-- The weight vanishes from `2` on. -/
theorem pushWeight_of_two_le {r : ℝ} (hr : 2 ≤ r) : pushWeight r = 0 := by
  rw [pushWeight, expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

/-- The weight starts at `1`. -/
theorem pushWeight_zero : pushWeight 0 = 1 := by
  rw [pushWeight, expNegInvGlue, if_neg (by norm_num), ← exp_add]
  norm_num

/-- The derivative of the weight left of `2`. -/
theorem hasDerivAt_pushWeight {r : ℝ} (hr : r < 2) :
    HasDerivAt pushWeight (-(exp (1 / 2) * (exp (-(2 - r)⁻¹) / (2 - r) ^ 2))) r := by
  have hx : (0 : ℝ) < 2 - r := sub_pos.2 hr
  have h1 := (((hasDerivAt_id r).const_sub 2).inv hx.ne').neg.exp.const_mul (exp (1 / 2))
  refine (h1.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [gt_mem_nhds hr] with t ht
    have htpos : ¬ 2 - t ≤ 0 := by linarith
    simp only [pushWeight, expNegInvGlue, if_neg htpos, id_eq, Pi.neg_apply, Pi.inv_apply]
  · simp only [id_eq, Pi.neg_apply, Pi.inv_apply]
    ring

/-- The elementary bound `exp (-y) * y ^ 2 ≤ 4 * exp (-2)`. -/
theorem exp_neg_mul_sq_le {y : ℝ} (hy : 0 ≤ y) : exp (-y) * y ^ 2 ≤ 4 * exp (-2) := by
  have h : y / 2 ≤ exp (y / 2 - 1) := by linarith [add_one_le_exp (y / 2 - 1)]
  have h2 : (y / 2) ^ 2 ≤ exp (y / 2 - 1) ^ 2 := by gcongr
  rw [sq (exp _), ← exp_add] at h2
  calc exp (-y) * y ^ 2 = 4 * (exp (-y) * (y / 2) ^ 2) := by ring
    _ ≤ 4 * (exp (-y) * exp (y / 2 - 1 + (y / 2 - 1))) := by gcongr
    _ = 4 * exp (-2) := by rw [← exp_add]; ring_nf

/-- The derivative of the weight is above `-1`. -/
theorem neg_one_lt_deriv_pushWeight (r : ℝ) : -1 < deriv pushWeight r := by
  rcases lt_or_ge r 2 with hr | hr
  · rw [(hasDerivAt_pushWeight hr).deriv, neg_lt_neg_iff]
    have hx : (0 : ℝ) < 2 - r := sub_pos.2 hr
    have hb : exp (-(2 - r)⁻¹) / (2 - r) ^ 2 ≤ 4 * exp (-2) := by
      have := exp_neg_mul_sq_le (inv_nonneg.2 hx.le)
      rwa [inv_pow, ← div_eq_mul_inv] at this
    have he : (4 : ℝ) < exp (3 / 2) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, exp_add]
      have h1 := exp_one_gt_d9
      have h2 : (1 / 2 : ℝ) + 1 ≤ exp (1 / 2) := add_one_le_exp _
      nlinarith
    calc exp (1 / 2) * (exp (-(2 - r)⁻¹) / (2 - r) ^ 2) ≤ exp (1 / 2) * (4 * exp (-2)) := by
          gcongr
      _ = 4 / exp (3 / 2) := by
          rw [div_eq_mul_inv 4, ← exp_neg, mul_left_comm, ← exp_add]
          norm_num
      _ < 1 := (div_lt_one (exp_pos _)).2 he
  · have hmin : IsLocalMin pushWeight r := Filter.Eventually.of_forall fun t => by
      rw [pushWeight_of_two_le hr]
      exact pushWeight_nonneg t
    rw [hmin.deriv_eq_zero]
    norm_num

/-- The profile `r ↦ r + c * pushWeight r` has a positive derivative for `0 ≤ c ≤ 1`. -/
theorem one_add_mul_deriv_pushWeight_pos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (r : ℝ) :
    0 < 1 + c * deriv pushWeight r := by
  have h := neg_one_lt_deriv_pushWeight r
  rcases le_or_gt 0 (deriv pushWeight r) with h0 | h0
  · nlinarith
  · nlinarith

/-- The profile is increasing. -/
theorem strictMono_add_pushWeight {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    StrictMono fun r => r + c * pushWeight r :=
  strictMono_of_deriv_pos fun r => by
    rw [((hasDerivAt_id' r).fun_add ((contDiff_pushWeight.differentiable (by simp)
      r).hasDerivAt.const_mul c)).deriv]
    exact one_add_mul_deriv_pushWeight_pos hc0 hc1 r

/-- With the full weight a positive radius is carried above `1`. -/
theorem one_lt_add_pushWeight {r : ℝ} (hr : 0 < r) : 1 < r + pushWeight r := by
  simpa [pushWeight_zero] using strictMono_add_pushWeight zero_le_one le_rfl hr

end LatticeConjectures.Skein
