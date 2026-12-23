/-
A strand in front of the legs of a 1-handle goes behind them.
-/
import Canon.Lemmas.FurtherNotions.KirbySteps.TurnStep

/-!
# Passing under a foot

A strand passes in front of the legs on a foot of a standing 1-handle.  An isotopy of the front face
brings it down in front of the foot, under the foot, and up again behind the foot.

## Main definitions

* `FurtherNotions.RelativeHandlebody.passUnder`: the isotopy.

## Main results

* `FurtherNotions.RelativeHandlebody.isFaceIsotopy_passUnder`
-/

open Set Function Metric TangleB FurtherNotions.KirbySteps
open FarFloer.HaydenSundberg (hump contDiff_hump hump_eq_one hump_eq_zero)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable (x₀ : ℝ)

/-! ### The isotopy -/

/-- A smooth function of the squared distance from the axis: `1` up to the distance `1 / 4` and `0`
from `5 / 16` on. -/
def liftRadius (r : ℝ) : ℝ :=
  hump (1 / 16) (25 / 256) r

/-- Up to the distance `1 / 4` from the axis the points are lifted by the full amount. -/
theorem liftRadius_of_le {r : ℝ} (h : r ≤ 1 / 16) : liftRadius r = 1 :=
  hump_eq_one (by norm_num) h

/-- Points near the vertical axis over `(x₀, 0)` are lifted by `c`. -/
def liftAxis (c : ℝ) (p : Space) : Space :=
  raise (c * liftRadius (axisDist x₀ p)) p

/-- Lifting a point does not change its distance from the axis. -/
theorem axisDist_raise (c : ℝ) (p : Space) : axisDist x₀ (raise c p) = axisDist x₀ p := by
  simp [axisDist]

/-- Lowering the points near the axis undoes lifting them. -/
theorem liftAxis_neg_liftAxis (c : ℝ) (p : Space) : liftAxis x₀ (-c) (liftAxis x₀ c p) = p := by
  rw [liftAxis, liftAxis, axisDist_raise, raise_raise, neg_mul, add_neg_cancel, raise_zero, id]

/-- The lift of the points near the axis is a smooth map. -/
theorem contDiff_liftAxis (c : ℝ) : ContDiff ℝ ∞ (liftAxis x₀ c) := by
  have h : ∀ i, ContDiff ℝ ∞ fun p : Space => p i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff
  have hr : ContDiff ℝ ∞ fun p : Space => c * liftRadius (axisDist x₀ p) :=
    contDiff_const.mul (contDiff_hump.comp
      ((((h 0).sub contDiff_const).pow 2).add ((h 1).pow 2)))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · simpa [liftAxis] using h 0
  · simpa [liftAxis] using h 1
  · simpa [liftAxis] using (h 2).add hr

/-- The distance of the passing strand from the plane `y = 0`, over the abscissa `x`. -/
def passDepth (x : ℝ) : ℝ :=
  hump (25 / 256) (49 / 256) ((x - x₀) ^ 2) / 2

/-- The points are moved back by the amount `2 u passDepth χ`, for `χ` at the height. -/
def moveBack (χ : ℝ → ℝ) (u : ℝ) (p : Space) : Space :=
  !₂[p 0, p 1 + u * (2 * passDepth x₀ (p 0) * χ (p 2)), p 2]

variable {χ : ℝ → ℝ} {c : ℝ}

/-- Two moves to the back add up. -/
theorem moveBack_moveBack (u u' : ℝ) (p : Space) :
    moveBack x₀ χ u (moveBack x₀ χ u' p) = moveBack x₀ χ (u' + u) p := by
  ext i
  fin_cases i <;> simp [moveBack]
  ring

/-- The move to the back is smooth in the time and the point. -/
theorem contDiff_moveBack (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ fun q : ℝ × Space => moveBack x₀ χ q.1 q.2 := by
  have h : ∀ i, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hd : ContDiff ℝ ∞ fun q : ℝ × Space => passDepth x₀ (q.2 0) :=
    (contDiff_hump.comp (((h 0).sub contDiff_const).pow 2)).div_const _
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact h 0
  · exact (h 1).add (contDiff_fst.mul ((contDiff_const.mul hd).mul (hχ.comp (h 2))))
  · exact h 2

/-- **Passing under a foot**: near the axis over `(x₀, 0)` the points are lifted by `c`, then they
are moved back, and then lowered again. -/
def passUnder (χ : ℝ → ℝ) (c u : ℝ) (p : Space) : Space :=
  liftAxis x₀ (-c) (moveBack x₀ χ u (liftAxis x₀ c p))

/-- Two passages under a foot add up. -/
theorem passUnder_passUnder (u u' : ℝ) (p : Space) :
    passUnder x₀ χ c u (passUnder x₀ χ c u' p) = passUnder x₀ χ c (u' + u) p := by
  have h : ∀ p, liftAxis x₀ c (liftAxis x₀ (-c) p) = p := fun p => by
    simpa using liftAxis_neg_liftAxis x₀ (-c) p
  rw [passUnder, passUnder, h, moveBack_moveBack, passUnder]

/-- The points that are moved lie near the plane `x = x₀` and, when they are lifted, at the heights
at which `χ` is not zero. -/
theorem passUnder_of_eq_zero (u : ℝ) {p : Space}
    (h : passDepth x₀ (p 0) * χ (p 2 + c * liftRadius (axisDist x₀ p)) = 0) :
    passUnder x₀ χ c u p = p := by
  have e : moveBack x₀ χ u (liftAxis x₀ c p) = liftAxis x₀ c p := by
    ext i
    fin_cases i
    · simp [moveBack]
    · have h' : u * (2 * passDepth x₀ (p 0) * χ (p 2 + c * liftRadius (axisDist x₀ p))) = 0 := by
        rw [mul_assoc 2, h, mul_zero, mul_zero]
      simpa [moveBack, liftAxis] using h'
    · simp [moveBack]
  rw [passUnder, e, liftAxis_neg_liftAxis]

/-- At the time zero no point passes under a foot. -/
theorem passUnder_zero (p : Space) : passUnder x₀ χ c 0 p = p := by
  have e : moveBack x₀ χ 0 (liftAxis x₀ c p) = liftAxis x₀ c p := by
    ext i
    fin_cases i <;> simp [moveBack]
  rw [passUnder, e, liftAxis_neg_liftAxis]

/-- The passage under a foot is smooth in the time and the point. -/
theorem contDiff_passUnder (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ fun q : ℝ × Space => passUnder x₀ χ c q.1 q.2 := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × Space => (q.1, liftAxis x₀ c q.2) :=
    contDiff_fst.prodMk ((contDiff_liftAxis x₀ c).comp contDiff_snd)
  have h2 := (contDiff_moveBack x₀ hχ).comp h1
  exact (contDiff_liftAxis x₀ (-c)).comp h2

/-- At every time the passage under a foot is a smooth map of space. -/
theorem contDiff_passUnder_apply (hχ : ContDiff ℝ ∞ χ) (u : ℝ) :
    ContDiff ℝ ∞ (passUnder x₀ χ c u) := by
  have h1 : ContDiff ℝ ∞ fun p : Space => (u, p) := contDiff_const.prodMk contDiff_id
  have h2 := (contDiff_passUnder x₀ (c := c) hχ).comp h1
  exact h2

/-- Passing under a foot is an isotopy of the front face when it moves no point on the floor, on the
ceiling or in a foot there. -/
theorem isFaceIsotopy_passUnder {s t : ℕ} {h : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h0 : ∀ p ∈ {p | p 2 ≤ 0} ∪ balls (standardFeet s 0),
      passDepth x₀ (p 0) * χ (p 2 + c * liftRadius (axisDist x₀ p)) = 0)
    (h1 : ∀ p ∈ {p | h ≤ p 2} ∪ balls (standardFeet t h),
      passDepth x₀ (p 0) * χ (p 2 + c * liftRadius (axisDist x₀ p)) = 0) :
    Handlebody.IsFaceIsotopy s t h h (passUnder x₀ χ c) where
  contDiff := contDiff_passUnder x₀ hχ
  zero := funext (passUnder_zero x₀)
  exists_inverse u := ⟨passUnder x₀ χ c (-u), contDiff_passUnder_apply x₀ hχ _, fun p => by
      rw [passUnder_passUnder, add_neg_cancel, passUnder_zero], fun p => by
      rw [passUnder_passUnder, neg_add_cancel, passUnder_zero]⟩
  floor u p hp := passUnder_of_eq_zero x₀ u (h0 p hp)
  ceiling := ⟨fun _ => 0, (sub_self h).symm, fun u p hp => by
    rw [passUnder_of_eq_zero x₀ u (h1 p hp), raise_zero, id]⟩

/-! ### The cut-off at the heights of the strand -/

/-- A smooth function of the height that is `1` between `a` and `b`, and `0` up to `a - 1 / 16` and
from `b + η` on. -/
def passHeight (a b η z : ℝ) : ℝ :=
  Real.smoothTransition (16 * (z - a) + 1) * hump b (b + η) z

variable {a b η : ℝ}

/-- The function of the height that cuts off the passage is smooth. -/
theorem contDiff_passHeight (a b η : ℝ) : ContDiff ℝ ∞ (passHeight a b η) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
    (contDiff_id.sub contDiff_const)).add contDiff_const)).mul contDiff_hump

/-- Below the height `a - 1 / 16` no point passes under the foot. -/
theorem passHeight_of_le {z : ℝ} (hz : z ≤ a - 1 / 16) : passHeight a b η z = 0 := by
  rw [passHeight, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

/-- From the height `b + η` on no point passes under the foot. -/
theorem passHeight_of_ge (hη : 0 < η) {z : ℝ} (hz : b + η ≤ z) : passHeight a b η z = 0 := by
  rw [passHeight, hump_eq_zero (by linarith) hz, mul_zero]

/-- Between the heights `a` and `b` the points pass under the foot by the full amount. -/
theorem passHeight_of_mem (hη : 0 < η) {z : ℝ} (hz : z ∈ Icc a b) : passHeight a b η z = 1 := by
  rw [passHeight, Real.smoothTransition.one_of_one_le (by linarith [hz.1]),
    hump_eq_one (by linarith) hz.2, mul_one]

/-- Far from the legs the passing strand lies in the plane `y = 0`. -/
theorem passDepth_of_ge {x : ℝ} (hx : 7 / 16 ≤ |x - x₀|) : passDepth x₀ x = 0 := by
  rw [passDepth, hump_eq_zero (by norm_num), zero_div]
  rw [← sq_abs]
  nlinarith

/-- Over the legs the passing strand has the distance `1 / 2` from the plane `y = 0`. -/
theorem passDepth_of_le {x : ℝ} (hx : |x - x₀| ≤ 5 / 16) : passDepth x₀ x = 1 / 2 := by
  rw [passDepth, hump_eq_one (by norm_num)]
  rw [← sq_abs]
  nlinarith [abs_nonneg (x - x₀)]

/-- The passing strand stays away from the axis. -/
theorem liftRadius_of_passDepth_le {x y : ℝ} (h : passDepth x₀ x - 1 / 16 ≤ |y|) :
    liftRadius ((x - x₀) ^ 2 + y ^ 2) = 0 := by
  obtain hx | hx := le_or_gt (5 / 16) |x - x₀|
  · refine hump_eq_zero (by norm_num) ?_
    rw [← sq_abs (x - x₀)]
    nlinarith [sq_nonneg y]
  · rw [passDepth_of_le x₀ hx.le] at h
    refine hump_eq_zero (by norm_num) ?_
    rw [← sq_abs y]
    nlinarith [sq_nonneg (x - x₀)]

/-- The passing strand is not lifted. -/
theorem liftAxis_strand (c : ℝ) {x y z : ℝ} (h : passDepth x₀ x - 1 / 16 ≤ |y|) :
    liftAxis x₀ c !₂[x, y, z] = !₂[x, y, z] := by
  have e : liftRadius (axisDist x₀ !₂[x, y, z]) = 0 := liftRadius_of_passDepth_le x₀ h
  rw [liftAxis, e, mul_zero, raise_zero, id]

/-- The strand in front of the legs goes behind them. -/
theorem passUnder_one_strand {x r z : ℝ} (hr : |r| ≤ 1 / 16) (hz : χ z = 1) :
    passUnder x₀ χ c 1 !₂[x, -passDepth x₀ x - r, z] = !₂[x, passDepth x₀ x - r, z] := by
  have hr' := abs_le.1 hr
  have e : moveBack x₀ χ 1 !₂[x, -passDepth x₀ x - r, z] = !₂[x, passDepth x₀ x - r, z] := by
    ext i
    fin_cases i
    · simp [moveBack]
    · simp [moveBack, hz]
      ring
    · simp [moveBack]
  rw [passUnder, liftAxis_strand x₀ c, e, liftAxis_strand x₀ (-c)]
  · exact le_trans (by linarith) (le_abs_self _)
  · exact le_trans (by linarith) (neg_le_abs _)

end FurtherNotions.RelativeHandlebody

end
