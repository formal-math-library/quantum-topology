/-
The equations of the sheets of a pane.
-/
import Canon.Lemmas.Lasagna.Twist.Neck.Profile
import Canon.Lemmas.FurtherNotions.Models.CableDots.Pane.Coords

/-!
# The equations of the sheets of a pane

In the height `v` and the place `u` of a pane, six units to a level and to half the gap of a pair,
the straight pair is `u² = M + χ` and the two arcs of a death and a birth are `u² = M - χ`, for the
bent square `M` of `v` and the cutoff `χ`.  The sheet `u² = M + cos t χ` changes from one to the
other along the component and is there a tube twice, about the axis `v` and about the axis `u`.
A dip of the bent square or of `u²` puts the pair of discs in the place of one of the tubes.  The
circle of a birth and a death is bent to the round circle, and the sweep of that is pinched.

## Main definitions

* `FoamCat.KirbyColour.bentSquare`, `heightCutoff`, `neckDip`: the profiles.
* `FoamCat.KirbyColour.straightFn`, `capCupFn`, `neckFn`, `capDipFn`, `straightDipFn`: the sheets
  of a pair.
* `FoamCat.KirbyColour.circleFn`, `roundFn`, `pinchedFn`: the sheets of a circle.
* `FoamCat.KirbyColour.paneFn`: an equation on the slice of a pane.
-/

open scoped Manifold ContDiff Topology
open Set Function
open Lasagna (copyRadius)

noncomputable section

namespace FoamCat.KirbyColour

open Lasagna.LevelSheet (Slice)
open Lasagna.TubeNeck (bulge)

/-- The cutoff of the heights: `1` up to `3`, zero from `√12` on. -/
def heightCutoff (v : ℝ) : ℝ := 1 - Real.smoothTransition ((v ^ 2 - 9) / 3)

/-- The square, bent to `36` from `11/2` on. -/
def bentSquare (v : ℝ) : ℝ :=
  v ^ 2 + (36 - v ^ 2) * Real.smoothTransition ((v ^ 2 - 49 / 4) / 18)

/-- The absolute value, smoothed within `1/5`. -/
def smoothAbs (v : ℝ) : ℝ :=
  Real.sqrt (v ^ 2 + (1 / 100) * (1 - Real.smoothTransition (50 * v ^ 2 - 1)))

/-- What the discs take from the square of the radius of the tube. -/
def discDrop (v : ℝ) : ℝ := 25 / 9 * bulge * expNegInvGlue (4 / 5 - smoothAbs v)

/-- The dip which puts the discs in the place of the tube. -/
def neckDip (v : ℝ) : ℝ := (1 + v ^ 2) * discDrop v

/-- The square of the place on the circle of a birth and a death, negative beyond the levels of
the pane. -/
def circleSquare (v : ℝ) : ℝ :=
  bentSquare (6 + v) - heightCutoff (6 + v) + (bentSquare (6 - v) - heightCutoff (6 - v)) - 36 -
    40 * Real.smoothTransition ((v ^ 2 - 36) / 12)

/-- The square of the radius of the pinched sweep of the round circle. -/
def pinchRadius (w : ℂ) : ℝ :=
  9 / 25 * (1 - (1 - paneInner w) * discDrop (Complex.arg w))

/-- The straight pair. -/
def straightFn (v u : ℝ) (_w : ℂ) : ℝ := u ^ 2 - bentSquare v - heightCutoff v

/-- The arcs of a death and a birth. -/
def capCupFn (v u : ℝ) (_w : ℂ) : ℝ := u ^ 2 - bentSquare v + heightCutoff v

/-- The sheet with the two tubes. -/
def neckFn (v u : ℝ) (w : ℂ) : ℝ := u ^ 2 - bentSquare v - paneCos w * heightCutoff v

/-- Discs in the place of the tube about the axis of the heights. -/
def capDipFn (v u : ℝ) (w : ℂ) : ℝ := neckFn v u w + neckDip v

/-- Discs in the place of the tube about the axis of the places. -/
def straightDipFn (v u : ℝ) (w : ℂ) : ℝ := neckFn v u w - neckDip u

/-- The circle of a birth and a death. -/
def circleFn (v u : ℝ) (_w : ℂ) : ℝ := u ^ 2 - circleSquare v

/-- The round circle. -/
def roundFn (v u : ℝ) (_w : ℂ) : ℝ := u ^ 2 + v ^ 2 - 9 / 25

/-- The pinched sweep of the round circle. -/
def pinchedFn (v u : ℝ) (w : ℂ) : ℝ := u ^ 2 + v ^ 2 - pinchRadius w

/-- The straight change from one equation to another. -/
def mixFn (f g : ℝ → ℝ → ℂ → ℝ) (s : ℝ) (v u : ℝ) (w : ℂ) : ℝ :=
  (1 - s) * f v u w + s * g v u w

/-- The height of a level: six units to a level, zero in the middle. -/
def paneHeight (w : ℂ) : ℝ := 6 * (paneLevel w - 1)

/-- The middle of the places of a pair. -/
def pairMiddle (j : ℕ) : ℝ := (copyRadius j + copyRadius (j + 1)) / 2

/-- Half the gap of a pair. -/
def pairHalf (j : ℕ) : ℝ := (copyRadius (j + 1) - copyRadius j) / 2

/-- The place in units of a sixth of half the gap of the pair. -/
def pairPlace (j : ℕ) (x : ℝ) : ℝ := 6 * (x - pairMiddle j) / pairHalf j

/-- An equation in height, place and angle on the slice, signed with the direction of the lower
parallel of the pair. -/
def paneFn (j : ℕ) (f : ℝ → ℝ → ℂ → ℝ) (q : Slice) : ℝ :=
  parallelSign j * f (paneHeight q.1) (pairPlace j q.2) q.1

theorem pairHalf_pos (j : ℕ) : 0 < pairHalf j := by
  have h : copyRadius j < copyRadius (j + 1) := by
    rw [copyRadius, copyRadius, div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith
  unfold pairHalf
  linarith

theorem pairPlace_middle_add (j : ℕ) (u : ℝ) :
    pairPlace j (pairMiddle j + pairHalf j * u / 6) = u := by
  rw [pairPlace]
  field_simp [(pairHalf_pos j).ne']
  ring

theorem pairPlace_lower (j : ℕ) : pairPlace j (copyRadius j) = -6 := by
  rw [pairPlace, div_eq_iff (pairHalf_pos j).ne', pairMiddle, pairHalf]
  ring

theorem pairPlace_upper (j : ℕ) : pairPlace j (copyRadius (j + 1)) = 6 := by
  rw [pairPlace, div_eq_iff (pairHalf_pos j).ne', pairMiddle, pairHalf]
  ring

theorem heightCutoff_mem (v : ℝ) : heightCutoff v ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem heightCutoff_eq_one {v : ℝ} (h : v ^ 2 ≤ 9) : heightCutoff v = 1 := by
  rw [heightCutoff, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem heightCutoff_eq_zero {v : ℝ} (h : 12 ≤ v ^ 2) : heightCutoff v = 0 := by
  rw [heightCutoff, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

theorem bentSquare_eq_sq {v : ℝ} (h : v ^ 2 ≤ 49 / 4) : bentSquare v = v ^ 2 := by
  rw [bentSquare, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

theorem bentSquare_eq {v : ℝ} (h : 121 / 4 ≤ v ^ 2) : bentSquare v = 36 := by
  rw [bentSquare, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem smoothAbs_eq {v : ℝ} (h : 1 / 25 ≤ v ^ 2) : smoothAbs v = |v| := by
  rw [smoothAbs, Real.smoothTransition.one_of_one_le (by linarith), sub_self, mul_zero, add_zero,
    Real.sqrt_sq_eq_abs]

theorem smoothAbs_sq_pos (v : ℝ) :
    0 < v ^ 2 + (1 / 100) * (1 - Real.smoothTransition (50 * v ^ 2 - 1)) := by
  rcases le_or_gt (v ^ 2) (1 / 50) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    nlinarith [sq_nonneg v]
  · nlinarith [Real.smoothTransition.le_one (50 * v ^ 2 - 1)]

theorem discDrop_eq_zero {v : ℝ} (h : 4 / 5 ≤ |v|) : discDrop v = 0 := by
  rw [discDrop, smoothAbs_eq (by nlinarith [sq_abs v, abs_nonneg v]),
    expNegInvGlue.zero_of_nonpos (by linarith), mul_zero]

theorem discDrop_nonneg (v : ℝ) : 0 ≤ discDrop v :=
  mul_nonneg (mul_nonneg (by norm_num) Lasagna.TubeNeck.bulge_pos.le) (expNegInvGlue.nonneg _)

/-- The bent square is at most `36`. -/
theorem bentSquare_le (v : ℝ) : bentSquare v ≤ 36 := by
  rcases le_or_gt (121 / 4) (v ^ 2) with h | h
  · rw [bentSquare_eq h]
  · unfold bentSquare
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 36 - v ^ 2 by linarith)
      (sub_nonneg.2 (Real.smoothTransition.le_one ((v ^ 2 - 49 / 4) / 18)))]

theorem expNegInvGlue_of_pos {a : ℝ} (h : 0 < a) : expNegInvGlue a = Real.exp (-a⁻¹) := by
  simp [expNegInvGlue, not_le.2 h]

/-- The drop exceeds `1` below `3/10`. -/
theorem one_lt_discDrop {v : ℝ} (h : |v| < 3 / 10) : 1 < discDrop v := by
  have hs : smoothAbs v < 3 / 10 := by
    rcases le_or_gt (1 / 25) (v ^ 2) with h' | h'
    · rwa [smoothAbs_eq h']
    · rw [smoothAbs, Real.sqrt_lt' (by norm_num)]
      linarith [Real.smoothTransition.nonneg (50 * v ^ 2 - 1)]
  have hlt : expNegInvGlue (1 / 2) < expNegInvGlue (4 / 5 - smoothAbs v) := by
    rw [expNegInvGlue_of_pos (by norm_num), expNegInvGlue_of_pos (by linarith), Real.exp_lt_exp,
      neg_lt_neg_iff]
    exact inv_strictAnti₀ (by norm_num) (by linarith)
  rw [discDrop]
  nlinarith [Lasagna.TubeNeck.bulge_mul_half, mul_lt_mul_of_pos_left hlt Lasagna.TubeNeck.bulge_pos]

theorem contDiff_heightCutoff : ContDiff ℝ ∞ heightCutoff :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))

theorem contDiff_bentSquare : ContDiff ℝ ∞ bentSquare :=
  (contDiff_id.pow 2).add ((contDiff_const.sub (contDiff_id.pow 2)).mul
    (Real.smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)))

theorem contDiff_discDrop : ContDiff ℝ ∞ discDrop := by
  have hs : ContDiff ℝ ∞ smoothAbs :=
    ((contDiff_id.pow 2).add (contDiff_const.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const))))).sqrt
      fun v => (smoothAbs_sq_pos v).ne'
  exact contDiff_const.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub hs))

theorem contDiff_neckDip : ContDiff ℝ ∞ neckDip :=
  (contDiff_const.add (contDiff_id.pow 2)).mul contDiff_discDrop

theorem contDiff_circleSquare : ContDiff ℝ ∞ circleSquare :=
  ((((contDiff_bentSquare.comp (contDiff_const.add contDiff_id)).sub
    (contDiff_heightCutoff.comp (contDiff_const.add contDiff_id))).add
    ((contDiff_bentSquare.comp (contDiff_const.sub contDiff_id)).sub
      (contDiff_heightCutoff.comp (contDiff_const.sub contDiff_id)))).sub contDiff_const).sub
    (contDiff_const.mul (Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _)))

theorem contDiff_paneHeight : ContDiff ℝ ∞ paneHeight :=
  contDiff_const.mul (contDiff_paneLevel.sub contDiff_const)

theorem contDiff_pairPlace (j : ℕ) : ContDiff ℝ ∞ (pairPlace j) :=
  (contDiff_const.mul (contDiff_id.sub contDiff_const)).div_const _

/-- A smooth equation gives a smooth function on the slice. -/
theorem contDiff_paneFn (j : ℕ) {f : ℝ → ℝ → ℂ → ℝ}
    (hf : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => f p.1 p.2.1 p.2.2) : ContDiff ℝ ∞ (paneFn j f) :=
  contDiff_const.mul (hf.comp ((contDiff_paneHeight.comp contDiff_fst).prodMk
    (((contDiff_pairPlace j).comp contDiff_snd).prodMk contDiff_fst)))

theorem contDiff_neckFn : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℂ => neckFn p.1 p.2.1 p.2.2 :=
  (((contDiff_fst.comp contDiff_snd).pow 2).sub (contDiff_bentSquare.comp contDiff_fst)).sub
    ((contDiff_paneCos.comp (contDiff_snd.comp contDiff_snd)).mul
      (contDiff_heightCutoff.comp contDiff_fst))

end FoamCat.KirbyColour

end
