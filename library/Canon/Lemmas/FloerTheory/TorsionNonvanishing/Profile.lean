/-
The profile of a winding there and back about a dual circle, and affine parts of bands.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandShift
import Canon.Lemmas.FloerAnalysis.SURG.BandScale
import Canon.Lemmas.Analysis.SmoothReparametrisation

/-!
# Winding there and back

Across a band `|t| < 1` about a circle that a closed curve crosses in one radius, the curve is
wound `n` times backwards, `2 n` times forwards, stays in the middle `|t| ≤ 1/2` at `n` turns and
returns to none near the far side.  The number of turns is strictly monotone on each of the three
winding pieces; halfway up the rising piece, at `t = -3/4`, it is none, and at the turning height
`t = -17/20` it is `-n`.  Since the winding returns to none, the twist with this shift does not
change the isotopy class of a circle.

## Main definitions

* `FloerTheory.TorsionNonvanishing.turns`, `turnShift`: the profile and the shift.
* `FloerTheory.TorsionNonvanishing.subBand`: an affine part of a band.

## Main results

* `FloerTheory.TorsionNonvanishing.isShift_turnShift`: the shift is one.
* `FloerTheory.TorsionNonvanishing.isBand_subBand`: an affine part of a band is a band.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Real Manifold

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand)

/-- The number of turns at the height `t`: down to `-n` on `[-19/20, -17/20]`, up to `n` on
`[-17/20, -13/20]`, `n` in the middle, down to `0` on `[13/20, 17/20]`. -/
def turns (n : ℤ) (t : ℝ) : ℝ :=
  n * (2 * smoothStep (-17 / 20) (-13 / 20) t - smoothStep (-19 / 20) (-17 / 20) t -
    smoothStep (13 / 20) (17 / 20) t)

/-- The shift of the winding: `2 π` times the turns. -/
def turnShift (n : ℤ) (t : ℝ) : ℝ :=
  2 * π * turns n t

variable {n : ℤ} {t : ℝ}

/-- The turns are smooth. -/
theorem contDiff_turns (n : ℤ) : ContDiff ℝ ∞ (turns n) :=
  contDiff_const.mul (((contDiff_const.mul (contDiff_smoothStep _ _)).sub
    (contDiff_smoothStep _ _)).sub (contDiff_smoothStep _ _))

/-- Without winding there are no turns. -/
@[simp]
theorem turns_zero (t : ℝ) : turns 0 t = 0 := by
  simp [turns]

/-- Below the band there are no turns. -/
theorem turns_of_le (h : t ≤ -19 / 20) : turns n t = 0 := by
  rw [turns, smoothStep_of_le (by norm_num) (by linarith), smoothStep_of_le (by norm_num) h,
    smoothStep_of_le (by norm_num) (by linarith)]
  ring

/-- On the first piece the turns fall from `0` to `-n`. -/
theorem turns_fall (h : t ≤ -17 / 20) :
    turns n t = -n * smoothStep (-19 / 20) (-17 / 20) t := by
  rw [turns, smoothStep_of_le (lo := -17 / 20) (by norm_num) h,
    smoothStep_of_le (lo := 13 / 20) (by norm_num) (by linarith)]
  ring

/-- On the second piece the turns rise from `-n` to `n`. -/
theorem turns_rise (h₁ : -17 / 20 ≤ t) (h₂ : t ≤ 13 / 20) :
    turns n t = n * (2 * smoothStep (-17 / 20) (-13 / 20) t - 1) := by
  rw [turns, smoothStep_of_ge (lo := -19 / 20) (by norm_num) h₁,
    smoothStep_of_le (lo := 13 / 20) (by norm_num) h₂]
  ring

/-- On the last piece the turns fall from `n` to `0`. -/
theorem turns_far (h : -13 / 20 ≤ t) :
    turns n t = n * (1 - smoothStep (13 / 20) (17 / 20) t) := by
  rw [turns, smoothStep_of_ge (lo := -17 / 20) (by norm_num) h,
    smoothStep_of_ge (lo := -19 / 20) (by norm_num) (by linarith)]
  ring

/-- In the middle there are `n` turns. -/
theorem turns_middle (h₁ : -13 / 20 ≤ t) (h₂ : t ≤ 13 / 20) : turns n t = n := by
  rw [turns_far h₁, smoothStep_of_le (by norm_num) h₂]
  ring

/-- Above the band there are no turns. -/
theorem turns_of_ge (h : 17 / 20 ≤ t) : turns n t = 0 := by
  rw [turns_far (by linarith), smoothStep_of_ge (by norm_num) h]
  ring

/-- At the turning height there are `-n` turns. -/
theorem turns_turn : turns n (-17 / 20) = -n := by
  rw [turns_rise le_rfl (by norm_num), smoothStep_of_le (by norm_num) le_rfl]
  ring

/-- Halfway up the rising piece there are no turns. -/
theorem turns_half : turns n (-3 / 4) = 0 := by
  rw [turns_rise (by norm_num) (by norm_num), smoothStep, smoothTransition]
  norm_num
  have := expNegInvGlue.pos_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)
  exact Or.inr (by field_simp; ring)

/-- Outside `|t| < 19/20` the shift is a whole number of periods. -/
theorem isShift_turnShift (n : ℤ) : IsShift (19 / 20) (turnShift n) :=
  ⟨by norm_num, contDiff_const.mul (contDiff_turns n), fun t ht => ⟨0, by
    rcases le_abs'.1 ht with h | h
    · simp [turnShift, turns_of_le (n := n) (by linarith : t ≤ -19 / 20)]
    · simp [turnShift, turns_of_ge (n := n) (by linarith : (17 : ℝ) / 20 ≤ t)]⟩⟩

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {G : ℝ × ℝ → S} {e c : ℝ}

/-- The part of the band `G` of half height `c` about the height `e`, as a band. -/
def subBand (G : ℝ × ℝ → S) (e c : ℝ) (p : ℝ × ℝ) : S :=
  G (p.1, c * p.2 + e)

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- The heights of a part lie in the band. -/
theorem abs_subBand_lt (hc : 0 < c) (hec : |e| + c ≤ 1) {u : ℝ} (hu : |u| < 1) :
    |c * u + e| < 1 := by
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_of_pos hc]
  nlinarith

/-- An affine part of a band is a band. -/
theorem isBand_subBand (hG : IsBand G) (hc : 0 < c) (hec : |e| + c ≤ 1) :
    IsBand (subBand G e c) where
  contMDiff := hG.contMDiff.comp
    (contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)).contMDiff
  periodic s u := hG.periodic s _
  isLocalDiffeomorphAt p hp := by
    have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, c * p.2 + e) :=
      contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)
    refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S ?_ (hG.isLocalDiffeomorphAt _
        (abs_subBand_lt hc hec hp))
    refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall fun y => hA.contMDiff y)
      ?_
    rw [mfderiv_eq_fderiv]
    have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1, c * p.2 + e))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul c).add_const e)
    rw [hd.fderiv]
    let L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr
      (ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 c hc.ne'))
    have hL : (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (c • ContinuousLinearMap.snd ℝ ℝ ℝ) =
        (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :=
      ContinuousLinearMap.ext fun v => Prod.ext rfl (by simp [L, mul_comm])
    rw [hL]
    exact L.bijective
  injective p q hp hq h := by
    obtain ⟨h2, hk⟩ := hG.injective (p.1, c * p.2 + e) (q.1, c * q.2 + e)
      (abs_subBand_lt hc hec hp) (abs_subBand_lt hc hec hq) h
    exact ⟨mul_left_cancel₀ hc.ne' (add_right_cancel h2), hk⟩

end FloerTheory.TorsionNonvanishing
