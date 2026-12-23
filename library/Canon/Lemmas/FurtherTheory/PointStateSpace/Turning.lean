/-
The turning of two strands twisted below one of their ends, as a function of the loop parameter.
-/
import Canon.Lemmas.FurtherTheory.PointStateSpace.RibbonTwist
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The turning of a twisted strand

Along a loop parametrised by `u`, which is at the depth `1 - sin u / (1 - cos u)` below the first
end for `u` in `[π/2, 3π/2]`, the full twist of `FurtherTheory.RibbonTwist.turn` has made the
part `turning u` of a turn; it grows by `1` in each period.

## Main results

* `FurtherTheory.contDiff_turning`, `FurtherTheory.turning_add_two_pi`,
  `FurtherTheory.turning_of_mem`.
-/

open scoped ContDiff Topology
open Set Real Filter

noncomputable section

namespace FurtherTheory

/-- The turning in the first period. -/
def turningStep (v : ℝ) : ℝ :=
  if v ≤ π / 4 then 0 else RibbonTwist.turn (1 - sin v / (1 - cos v))

/-- The turning. -/
def turning (u : ℝ) : ℝ := ⌊u / (2 * π)⌋ + turningStep (u - ⌊u / (2 * π)⌋ * (2 * π))

/-- The cosine is below one inside a period. -/
theorem cos_lt_one_of_mem {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) (2 * π)) : cos v < 1 :=
  lt_of_le_of_ne (cos_le_one v) fun h =>
    hv.1.ne' ((cos_eq_one_iff_of_lt_of_lt (by linarith [hv.1, Real.pi_pos]) hv.2).1 h)

/-- The turning in the first period is the turn at the depth of the loop. -/
theorem turningStep_eq {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) (2 * π)) :
    turningStep v = RibbonTwist.turn (1 - sin v / (1 - cos v)) := by
  rw [turningStep]
  split_ifs with h
  · have hp := Real.pi_pos
    have hs : 0 ≤ sin v := (sin_pos_of_pos_of_lt_pi hv.1 (by linarith)).le
    have hc : 0 ≤ cos v := cos_nonneg_of_mem_Icc ⟨by linarith [hv.1], by linarith⟩
    refine (RibbonTwist.turn_of_le ?_).symm
    have h1 : 1 ≤ sin v / (1 - cos v) := by
      rw [le_div_iff₀ (by linarith [cos_lt_one_of_mem hv]), one_mul]
      nlinarith [Real.sin_sq_add_cos_sq v, mul_nonneg hs hc]
    linarith
  · rfl

/-- The turning in any period. -/
theorem turning_eq_add {u : ℝ} {n : ℤ} (h0 : 0 ≤ u - n * (2 * π))
    (h1 : u - n * (2 * π) < 2 * π) : turning u = n + turningStep (u - n * (2 * π)) := by
  have hn : ⌊u / (2 * π)⌋ = n := by
    rw [Int.floor_eq_iff, le_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
    constructor <;> nlinarith
  rw [turning, hn]

/-- The turning on the lower half of a loop. -/
theorem turning_of_mem {u : ℝ} (hu : u ∈ Icc (π / 2) (3 * π / 2)) :
    turning u = RibbonTwist.turn (1 - sin u / (1 - cos u)) := by
  have hp := Real.pi_pos
  rw [turning_eq_add (n := 0) (by simp; linarith [hu.1]) (by simp; linarith [hu.2])]
  simp only [Int.cast_zero, zero_add, zero_mul, sub_zero]
  exact turningStep_eq ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- The turning grows by one in a period. -/
theorem turning_add_two_pi (u : ℝ) : turning (u + 2 * π) = turning u + 1 := by
  have hd : (u + 2 * π) / (2 * π) = u / (2 * π) + (1 : ℤ) := by
    push_cast
    field_simp
  rw [turning, turning, hd, Int.floor_add_intCast]
  push_cast
  rw [show u + 2 * π - (⌊u / (2 * π)⌋ + 1) * (2 * π) = u - ⌊u / (2 * π)⌋ * (2 * π) by ring]
  ring

/-- The turning is smooth. -/
theorem contDiff_turning : ContDiff ℝ ∞ turning := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  set n : ℤ := ⌊u / (2 * π)⌋
  have h0 : 0 ≤ u - n * (2 * π) := by
    have := (le_div_iff₀ hp).1 (Int.floor_le (u / (2 * π)))
    linarith
  have h1 : u - n * (2 * π) < 2 * π := by
    have := (div_lt_iff₀ hp).1 (Int.lt_floor_add_one (u / (2 * π)))
    linarith
  rcases eq_or_lt_of_le h0 with h | h
  · refine (contDiffAt_const (c := (n : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show u - 1 / 2 < u by linarith)
      (show u < u + 1 / 2 by linarith)] with x hx
    have hp4 := Real.pi_gt_three
    rcases le_or_gt u x with hux | hux
    · rw [turning_eq_add (n := n) (by linarith) (by linarith [hx.2]), turningStep,
        if_pos (by linarith [hx.2]), add_zero]
    · have e : x - ((n - 1 : ℤ) : ℝ) * (2 * π) = x - u + 2 * π := by push_cast; linarith
      rw [turning_eq_add (n := n - 1) (by rw [e]; linarith [hx.1]) (by rw [e]; linarith), e,
        turningStep_eq ⟨by linarith [hx.1], by linarith⟩, Real.sin_add_two_pi,
        Real.cos_add_two_pi, RibbonTwist.turn_of_ge]
      · push_cast; ring
      · have hs : sin (x - u) ≤ 0 :=
          sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith [hx.1])
        have hc : 0 ≤ 1 - cos (x - u) := by linarith [cos_le_one (x - u)]
        linarith [div_nonpos_of_nonpos_of_nonneg hs hc]
  · have hev : turning =ᶠ[𝓝 u] fun x =>
        n + RibbonTwist.turn (1 - sin (x - n * (2 * π)) / (1 - cos (x - n * (2 * π)))) := by
      filter_upwards [Ioo_mem_nhds (show (n : ℝ) * (2 * π) < u by linarith)
        (show u < n * (2 * π) + 2 * π by linarith)] with x hx
      rw [turning_eq_add (n := n) (by linarith [hx.1]) (by linarith [hx.2]),
        turningStep_eq ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hne : (1 : ℝ) - cos (u - n * (2 * π)) ≠ 0 :=
      (by linarith [cos_lt_one_of_mem ⟨h, h1⟩] : (0 : ℝ) < 1 - cos (u - n * (2 * π))).ne'
    have hl : ContDiffAt ℝ ∞ (fun x : ℝ => x - n * (2 * π)) u := contDiffAt_id.sub contDiffAt_const
    exact contDiffAt_const.add (RibbonTwist.contDiff_turn.contDiffAt.comp u
      (contDiffAt_const.sub ((Real.contDiff_sin.contDiffAt.comp u hl).div
        (contDiffAt_const.sub (Real.contDiff_cos.contDiffAt.comp u hl)) hne)))

end FurtherTheory
