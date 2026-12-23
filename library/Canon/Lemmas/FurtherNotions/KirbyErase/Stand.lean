/-
An annulus in the plane whose inner part is bent upright.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Standing rings

The punctured plane is embedded in space such that the ring between the circles of radius `1` and
`2` stands upright over the circle of radius `3 / 2`, and nothing moves outside the disc of radius
`3`.

## Main definitions

* `FurtherNotions.KirbyErase.stand`: the embedding.

## Main results

* `FurtherNotions.KirbyErase.contDiffAt_stand`, `FurtherNotions.KirbyErase.injOn_stand` and
  `FurtherNotions.KirbyErase.injective_fderiv_stand`: it is an embedding.
-/

open Set Function Metric Complex
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbyErase

/-- The distance of the bent annulus from the axis, for the points at the distance `r`. -/
def standRadius (r : ℝ) : ℝ :=
  3 / 2 + (r - 3 / 2) * Real.smoothTransition (r - 2)

/-- The height of the bent annulus, for the points at the distance `r`. -/
def standHeight (ε ν r : ℝ) : ℝ :=
  2 * ε * ((r - 3 / 2) * (1 - Real.smoothTransition ((r - 2) / ν)))

/-- The bent annulus: the ring between the circles of radius `1` and `2` stands upright over the
circle of radius `3 / 2`, up to the heights `-ε` and `ε`. -/
def stand (ε ν : ℝ) (z : ℂ) : ℂ × ℝ :=
  ((standRadius ‖z‖ / ‖z‖) • z, standHeight ε ν ‖z‖)

variable {ε ν r : ℝ} {z : ℂ}

/-- The ring up to the radius `2` stands over the circle of radius `3 / 2`. -/
theorem standRadius_of_le (hr : r ≤ 2) : standRadius r = 3 / 2 := by
  rw [standRadius, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- Radii from `3` on do not change. -/
theorem standRadius_of_ge (hr : 3 ≤ r) : standRadius r = r := by
  rw [standRadius, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Up to the radius `2` the height is linear in the radius. -/
theorem standHeight_of_le (hν : 0 < ν) (hr : r ≤ 2) : standHeight ε ν r = 2 * ε * (r - 3 / 2) := by
  rw [standHeight, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (by linarith) hν.le), sub_zero, mul_one]

/-- Beyond the radius `2 + ν` the height is `0`. -/
theorem standHeight_of_ge (hν : 0 < ν) (hr : 2 + ν ≤ r) : standHeight ε ν r = 0 := by
  rw [standHeight, Real.smoothTransition.one_of_one_le ((one_le_div hν).2 (by linarith)), sub_self,
    mul_zero, mul_zero]

/-- Beyond the radius `2` the bent annulus is outside the circle of radius `3 / 2`. -/
theorem lt_standRadius (hr : 2 < r) : 3 / 2 < standRadius r := by
  have h1 := mul_pos (a := r - 3 / 2) (by linarith)
    (Real.smoothTransition.pos_of_pos (x := r - 2) (by linarith))
  rw [standRadius]
  linarith

/-- The bent annulus has no point inside the circle of radius `3 / 2`. -/
theorem three_halves_le_standRadius : 3 / 2 ≤ standRadius r :=
  (le_or_gt r 2).elim (fun h => (standRadius_of_le h).ge) fun h => (lt_standRadius h).le

/-- Radii below a bound of more than `3 / 2` stay below it. -/
theorem standRadius_lt {b : ℝ} (hb : 3 / 2 < b) (hr : r < b) : standRadius r < b := by
  rcases le_or_gt r 2 with h | h
  · rwa [standRadius_of_le h]
  · have h1 := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one (r - 2))
      (a := r - 3 / 2) (by linarith)
    rw [standRadius]
    linarith

/-- Beyond the radius `2` the new radius is strictly increasing. -/
theorem standRadius_lt_standRadius {s : ℝ} (hr : 2 < r) (hs : r < s) :
    standRadius r < standRadius s := by
  have h1 := Real.smoothTransition.monotone (show r - 2 ≤ s - 2 by linarith)
  have h2 := Real.smoothTransition.pos_of_pos (x := r - 2) (by linarith)
  rw [standRadius, standRadius]
  nlinarith

/-- The distance of the bent annulus from the axis. -/
theorem norm_stand_fst (hz : z ≠ 0) : ‖(stand ε ν z).1‖ = standRadius ‖z‖ := by
  have h1 := norm_pos_iff.2 hz
  have h2 := three_halves_le_standRadius (r := ‖z‖)
  show ‖(standRadius ‖z‖ / ‖z‖) • z‖ = _
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h1.le), div_mul_cancel₀ _ h1.ne']

/-- Outside the disc of radius `3` the annulus is flat. -/
theorem stand_of_three_le (hν : 0 < ν) (hν1 : ν ≤ 1) (hz : 3 ≤ ‖z‖) : stand ε ν z = (z, 0) := by
  rw [stand, standRadius_of_ge hz, standHeight_of_ge hν (by linarith), div_self (by linarith),
    one_smul]

/-- The height of the annulus is at most `ε * (1 + 2 * ν)`. -/
theorem abs_standHeight_le (hε : 0 < ε) (hν : 0 < ν) (hr : 1 - ν ≤ r) :
    |standHeight ε ν r| ≤ ε * (1 + 2 * ν) := by
  have h0 : 0 < ε * ν := mul_pos hε hν
  rcases le_or_gt (2 + ν) r with h | h
  · rw [standHeight_of_ge hν h, abs_zero]
    nlinarith
  · have h1 := Real.smoothTransition.nonneg ((r - 2) / ν)
    have h2 := Real.smoothTransition.le_one ((r - 2) / ν)
    have h3 : |(r - 3 / 2) * (1 - Real.smoothTransition ((r - 2) / ν))| ≤ 1 / 2 + ν := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h2)]
      have h4 : |r - 3 / 2| ≤ 1 / 2 + ν := abs_le.2 ⟨by linarith, by linarith⟩
      nlinarith [abs_nonneg (r - 3 / 2)]
    rw [standHeight, abs_mul, abs_of_pos (by linarith)]
    nlinarith

/-- The bent annulus has no double points. -/
theorem injOn_stand (hε : 0 < ε) (hν : 0 < ν) : InjOn (stand ε ν) {0}ᶜ := by
  intro z hz w hw h
  have hz0 : z ≠ 0 := hz
  have hw0 : w ≠ 0 := hw
  have h1 : standRadius ‖z‖ = standRadius ‖w‖ := by
    rw [← norm_stand_fst (ε := ε) (ν := ν) hz0, h, norm_stand_fst hw0]
  have h2 : standHeight ε ν ‖z‖ = standHeight ε ν ‖w‖ := congrArg Prod.snd h
  have h3 : ‖z‖ = ‖w‖ := by
    rcases le_or_gt ‖z‖ 2 with hz2 | hz2 <;> rcases le_or_gt ‖w‖ 2 with hw2 | hw2
    · rw [standHeight_of_le hν hz2, standHeight_of_le hν hw2] at h2
      linarith [mul_left_cancel₀ (by positivity) h2]
    · rw [standRadius_of_le hz2] at h1
      exact absurd h1 (lt_standRadius hw2).ne
    · rw [standRadius_of_le hw2] at h1
      exact absurd h1 (lt_standRadius hz2).ne'
    · rcases lt_trichotomy ‖z‖ ‖w‖ with h4 | h4 | h4
      · exact absurd h1 (standRadius_lt_standRadius hz2 h4).ne
      · exact h4
      · exact absurd h1 (standRadius_lt_standRadius hw2 h4).ne'
  have h4 : (standRadius ‖z‖ / ‖z‖) • z = (standRadius ‖w‖ / ‖w‖) • w := congrArg Prod.fst h
  rw [← h3] at h4
  exact smul_right_injective ℂ (div_pos (by linarith [three_halves_le_standRadius (r := ‖z‖)])
    (norm_pos_iff.2 hz0)).ne' h4

/-- The new radius is a smooth function. -/
theorem contDiff_standRadius : ContDiff ℝ ∞ standRadius :=
  contDiff_const.add ((contDiff_id.sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)))

/-- The height is a smooth function. -/
theorem contDiff_standHeight : ContDiff ℝ ∞ (standHeight ε ν) :=
  contDiff_const.mul ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))))

/-- The bent annulus is smooth away from `0`. -/
theorem contDiffAt_stand (hz : z ≠ 0) : ContDiffAt ℝ ∞ (stand ε ν) z := by
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => ‖w‖) z := contDiffAt_norm ℝ hz
  exact (((contDiff_standRadius.contDiffAt.comp z h1).div h1 (norm_ne_zero_iff.2 hz)).smul
    contDiffAt_id).prodMk (contDiff_standHeight.contDiffAt.comp z h1)

/-- The bent annulus has no singular radius. -/
theorem deriv_standRadius_ne_zero_or (hε : 0 < ε) (hν : 0 < ν) (r : ℝ) :
    deriv standRadius r ≠ 0 ∨ deriv (standHeight ε ν) r ≠ 0 := by
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
  rcases le_or_gt r 2 with h | h
  · right
    have h1 : deriv Real.smoothTransition ((r - 2) / ν) = 0 := by
      refine IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hν.le)]
      exact Real.smoothTransition.nonneg x
    have h2 : HasDerivAt (fun x : ℝ => Real.smoothTransition ((x - 2) / ν)) 0 r := by
      have h3 := (hd ((r - 2) / ν)).hasDerivAt.comp r (((hasDerivAt_id r).sub_const 2).div_const ν)
      rwa [h1, zero_mul] at h3
    have h3 : HasDerivAt (standHeight ε ν) _ r := HasDerivAt.const_mul (2 * ε)
      ((((hasDerivAt_id r).sub_const (3 / 2)).mul (h2.const_sub 1)))
    rw [h3.deriv, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hν.le)]
    simp [hε.ne']
  · left
    have h2 := (hd (r - 2)).hasDerivAt.comp_sub_const r 2
    have h3 : HasDerivAt standRadius _ r :=
      HasDerivAt.const_add (3 / 2) (((hasDerivAt_id r).sub_const (3 / 2)).mul h2)
    rw [h3.deriv]
    have h4 := Real.smoothTransition.pos_of_pos (x := r - 2) (by linarith)
    have h5 := mul_nonneg (a := r - 3 / 2) (by linarith)
      (Real.smoothTransition.monotone.deriv_nonneg (x := r - 2))
    simp only [id_eq, one_mul]
    linarith

/-- The bent annulus is immersed. -/
theorem injective_fderiv_stand (hε : 0 < ε) (hν : 0 < ν) (hz : z ≠ 0) :
    Injective (fderiv ℝ (stand ε ν) z) := by
  have hN : HasFDerivAt (fun w : ℂ => ‖w‖) (fderiv ℝ (fun w : ℂ => ‖w‖) z) z :=
    ((contDiffAt_norm ℝ hz (n := 1)).differentiableAt one_ne_zero).hasFDerivAt
  set n := fderiv ℝ (fun w : ℂ => ‖w‖) z
  have hz' := norm_ne_zero_iff.2 hz
  have hR : Differentiable ℝ standRadius := contDiff_standRadius.differentiable (by simp)
  have hH : Differentiable ℝ (standHeight ε ν) := contDiff_standHeight.differentiable (by simp)
  have hg : HasDerivAt (fun r => standRadius r / r) _ ‖z‖ :=
    (hR ‖z‖).hasDerivAt.div (hasDerivAt_id _) hz'
  have h1 := (hg.comp_hasFDerivAt z hN).smul (hasFDerivAt_id z)
  have h2 := (hH ‖z‖).hasDerivAt.comp_hasFDerivAt z hN
  have h3 : HasFDerivAt (stand ε ν) _ z := h1.prodMk h2
  rw [h3.fderiv, injective_iff_map_eq_zero]
  intro v hv
  obtain ⟨hv1, hv2⟩ := Prod.mk.inj hv
  have hs : (stand ε ν z).1 ≠ 0 := norm_ne_zero_iff.1
    (by linarith [norm_stand_fst (ε := ε) (ν := ν) hz, three_halves_le_standRadius (r := ‖z‖)])
  have h4 := (((contDiffAt_norm ℝ hs (n := 1)).differentiableAt one_ne_zero).hasFDerivAt.comp z
    h1).unique (((hR ‖z‖).hasDerivAt.comp_hasFDerivAt z hN).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hz)
        fun w hw => norm_stand_fst (ε := ε) (ν := ν) hw))
  have h5 := (DFunLike.congr_fun h4 v).symm.trans
    ((congrArg (fderiv ℝ norm (stand ε ν z).1) hv1).trans (map_zero _))
  have h6 : n v = 0 := (deriv_standRadius_ne_zero_or hε hν ‖z‖).elim
    (fun h => (mul_eq_zero.1 h5).resolve_left h) fun h => (mul_eq_zero.1 hv2).resolve_left h
  have h7 : (standRadius ‖z‖ / ‖z‖) • v + (_ * n v) • z = 0 := hv1
  rw [h6, mul_zero, zero_smul, add_zero] at h7
  exact (smul_eq_zero.1 h7).resolve_left
    (div_ne_zero (by linarith [three_halves_le_standRadius (r := ‖z‖)]) hz')

end FurtherNotions.KirbyErase

end
