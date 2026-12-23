/-
The ends of the handle in the plane.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Onto
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# The ends of the handle

The plane near an end of the handle is the three-space in the coordinates of the handle or, at the
other end, in their inversion.

## Main definitions

* `FurtherProofs.InstantonKnot.Handle.foot`: the neighbourhoods of the two ends in the plane.
* `FurtherProofs.InstantonKnot.Handle.expand`: their coordinates.

## Main results

* `FurtherProofs.InstantonKnot.Handle.slide_foot`: the coordinates of the handle.
* `FurtherProofs.InstantonKnot.Handle.exists_foot_eq`: the points of the two neighbourhoods.
-/

open scoped ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot.Handle

variable {p : ℝ × EuclideanSpace ℝ (Fin 3)} {x z : EuclideanSpace ℝ (Fin 3)} {s : Bool}

/-- The part of the handle with its collar lies over the ball. -/
theorem norm_snd_lt (h : spread p < 1 / 2) : ‖p.2‖ < 3 / 4 := by
  rw [spread] at h
  refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg (p.1 ^ 2 + 4 * p.2 0 ^ 2 - 3 / 2), sq_nonneg p.1, sq_nonneg (p.2 1),
    sq_nonneg (p.2 2)]

/-- The three-space as a neighbourhood of an end of the handle. -/
def foot : Bool → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  | true, z => (ofOffset 0 (shrink z)).2
  | false, z => (reflect (ofOffset 0 (shrink z))).2

/-- The coordinates round an end of the handle, from those of the handle. -/
def swap : Bool → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)
  | true, z => z
  | false, z => EuclideanGeometry.inversion 0 1 z

/-- The coordinates round an end of the handle. -/
def expand (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  √(8 / (1 - 2 * spread (0, x))) • offset (0, x)

theorem swap_swap (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) : swap s (swap s z) = z := by
  cases s
  exacts [EuclideanGeometry.inversion_inversion 0 one_ne_zero z, rfl]

theorem swap_inversion (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) :
    swap (!s) (EuclideanGeometry.inversion 0 1 z) = swap s z := by
  cases s
  exacts [rfl, EuclideanGeometry.inversion_inversion 0 one_ne_zero z]

theorem swap_ne_zero (s : Bool) (hz : z ≠ 0) : swap s z ≠ 0 := by
  cases s
  exacts [mt (EuclideanGeometry.inversion_eq_center one_ne_zero).1 hz, hz]

theorem exists_lt_norm_swap (hz : z ≠ 0) : ∃ s, 1 / 2 < ‖swap s z‖ := by
  rcases lt_or_ge (1 / 2) ‖z‖ with h | h
  · exact ⟨true, h⟩
  · refine ⟨false, ?_⟩
    change 1 / 2 < ‖EuclideanGeometry.inversion 0 1 z‖
    rw [← dist_zero_right, EuclideanGeometry.dist_inversion_center, dist_zero_right,
      lt_div_iff₀ (norm_pos_iff.2 hz)]
    linarith

theorem contDiffAt_swap (s : Bool) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (swap s) z := by
  cases s
  exacts [contDiffAt_const.inversion contDiffAt_const contDiffAt_id hz, contDiffAt_id]

theorem sq_le_add_shrink (z : EuclideanSpace ℝ (Fin 3)) : (0 : ℝ) ^ 2 ≤ 1 + shrink z 0 := by
  simpa using (add_apply_pos (norm_shrink_sq_lt z)).le

theorem offset_foot (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) :
    offset (0, foot s z) = shrink z := by
  cases s
  · exact (offset_reflect _).trans (offset_ofOffset (sq_le_add_shrink z))
  · exact offset_ofOffset (sq_le_add_shrink z)

theorem spread_foot (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) :
    spread (0, foot s z) = ‖z‖ ^ 2 / (8 + 2 * ‖z‖ ^ 2) := by
  rw [← norm_offset_sq, offset_foot, norm_shrink_sq]

theorem spread_foot_lt (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) :
    spread (0, foot s z) < 1 / 2 := by
  rw [← norm_offset_sq, offset_foot]
  exact norm_shrink_sq_lt z

theorem slide_foot (s : Bool) (hz : z ≠ 0) : slide (0, foot s z) = swap s z := by
  cases s
  · refine (slide_reflect (p := ofOffset 0 (shrink z)) ?_).trans
      (congrArg (EuclideanGeometry.inversion 0 1) (slide_shrink hz))
    have := norm_pos_iff.2 hz
    rw [spread_ofOffset (sq_le_add_shrink z), norm_shrink_sq]
    positivity
  · exact slide_shrink hz

theorem expand_foot (s : Bool) (z : EuclideanSpace ℝ (Fin 3)) : expand (foot s z) = z := by
  have h : 8 / (1 - 2 * (‖z‖ ^ 2 / (8 + 2 * ‖z‖ ^ 2))) = 8 + 2 * ‖z‖ ^ 2 := by
    have h1 : 1 - 2 * (‖z‖ ^ 2 / (8 + 2 * ‖z‖ ^ 2)) = 8 / (8 + 2 * ‖z‖ ^ 2) := by
      field_simp
      ring
    rw [h1, div_div_cancel₀ (by norm_num)]
  rw [expand, spread_foot, offset_foot, h, shrink, smul_inv_smul₀ (by positivity)]

theorem contDiff_foot (s : Bool) : ContDiff ℝ ∞ (foot s) := by
  have h1 : ContDiff ℝ ∞ shrink := by
    have h1 (z : EuclideanSpace ℝ (Fin 3)) : 8 + 2 * ‖z‖ ^ 2 ≠ 0 := by positivity
    exact (((contDiff_const.add (contDiff_const.mul (contDiff_norm_sq ℝ))).sqrt h1).inv fun z =>
      (Real.sqrt_pos.2 (by positivity)).ne').smul contDiff_id
  have h2 (i : Fin 3) : ContDiff ℝ ∞ fun z => shrink z i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp h1
  have h3 : ContDiff ℝ ∞ fun z => √(1 + shrink z 0 - 0 ^ 2) / 2 := by
    refine (((contDiff_const.add (h2 0)).sub contDiff_const).sqrt fun z => ?_).div_const 2
    simpa using (add_apply_pos (norm_shrink_sq_lt z)).ne'
  refine contDiff_euclidean.2 fun i => ?_
  cases s <;> fin_cases i
  exacts [h3.neg, (h2 1).div_const 2, (h2 2).div_const 2, h3, (h2 1).div_const 2,
    (h2 2).div_const 2]

theorem contDiffAt_expand (h : spread (0, x) < 1 / 2) : ContDiffAt ℝ ∞ expand x := by
  have h0 : 0 < 1 - 2 * spread (0, x) := by linarith
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 3) => ((0 : ℝ), x) :=
    contDiff_const.prodMk contDiff_id
  exact ((contDiffAt_const.div (contDiffAt_const.sub (contDiffAt_const.mul
    (contDiff_spread.comp h1).contDiffAt)) h0.ne').sqrt (div_pos (by norm_num) h0).ne').smul
      (contDiff_offset.comp h1).contDiffAt

/-- The two ends of the handle are on both sides of the middle. -/
theorem foot_true (z : EuclideanSpace ℝ (Fin 3)) : 1 / 4 < foot true z 0 := by
  have h1 : 1 / 2 < √(1 + shrink z 0 - 0 ^ 2) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    nlinarith [sq_apply_le (shrink z) 0, norm_shrink_sq_lt z]
  show 1 / 4 < √(1 + shrink z 0 - 0 ^ 2) / 2
  linarith

theorem foot_false (z : EuclideanSpace ℝ (Fin 3)) : foot false z 0 < -(1 / 4) :=
  neg_lt_neg (foot_true z)

/-- The points of the plane near the handle. -/
theorem exists_foot_eq (h : spread (0, x) < 1 / 2) : ∃ s z, foot s z = x := by
  have h0 : 0 < 1 - 2 * spread (0, x) := by linarith
  have h1 : shrink (expand x) = offset (0, x) := by
    have h1 : 8 + 2 * ‖expand x‖ ^ 2 = 8 / (1 - 2 * spread (0, x)) := by
      rw [expand, norm_smul, mul_pow, norm_offset_sq, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by positivity)]
      field_simp
      ring
    rw [shrink, h1, expand, inv_smul_smul₀ (Real.sqrt_pos.2 (by positivity)).ne']
  have h2 : √(1 + shrink (expand x) 0 - 0 ^ 2) / 2 = |x 0| := by
    rw [h1, ← Real.sqrt_sq_eq_abs, div_eq_iff two_ne_zero, ← Real.sqrt_sq (zero_le_two (α := ℝ)),
      ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    simp [offset]
    ring
  have h3 : shrink (expand x) 1 / 2 = x 1 := by simp [h1, offset]
  have h4 : shrink (expand x) 2 / 2 = x 2 := by simp [h1, offset]
  rcases le_total 0 (x 0) with h5 | h5
  · refine ⟨true, expand x, PiLp.ext fun i => ?_⟩
    fin_cases i
    exacts [h2.trans (abs_of_nonneg h5), h3, h4]
  · refine ⟨false, expand x, PiLp.ext fun i => ?_⟩
    fin_cases i
    exacts [neg_eq_iff_eq_neg.2 (h2.trans (abs_of_nonpos h5)), h3, h4]

end FurtherProofs.InstantonKnot.Handle
