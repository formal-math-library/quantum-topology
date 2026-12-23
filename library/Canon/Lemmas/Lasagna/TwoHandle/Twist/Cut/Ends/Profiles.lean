/-
The two profiles of the radial move at the ends of the cut.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Ends.RadialMove
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Cut.Sheets

/-!
# The profiles at the ends of the cut

One profile straightens the born band and leaves all it carries above the radius `3/4`; the other
halves the radius up to `19/20`, so that what it carries there ends inside the half ball.

## Main definitions and results

* `Lasagna.TwistModel.bandProfile`, `Lasagna.TwistModel.strandProfile`: the profiles.
* `Lasagna.TwistModel.bornBend_bandProfile`: the band is straightened.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Lasagna.TwistModel

open BornSphere

/-- The radius near the unit sphere: affine with slope `1/16` up to it, the identity from `2`. -/
def shellProfile (ρ : ℝ) : ℝ := (1 - rise 1 1 ρ) * (1 + (ρ - 1) / 16) + rise 1 1 ρ * ρ

/-- The profile of the band: half the radius up to `1/2`, `bornGrowth` on `[3/5, 3/4]`, near the
unit sphere after. -/
def bandProfile (ρ : ℝ) : ℝ :=
  (1 - rise (1 / 2) (1 / 10) ρ) * (ρ / 2) + rise (1 / 2) (1 / 10) ρ *
    ((1 - rise (3 / 4) (1 / 100) ρ) * bornGrowth ρ + rise (3 / 4) (1 / 100) ρ * shellProfile ρ)

/-- The profile of the strand: half the radius up to `19/20`. -/
def strandProfile (ρ : ℝ) : ℝ :=
  (1 - rise (19 / 20) (1 / 20) ρ) * (ρ / 2) + rise (19 / 20) (1 / 20) ρ * shellProfile ρ

theorem contDiff_shellProfile : ContDiff ℝ ∞ shellProfile :=
  ((contDiff_const.sub contDiff_rise).mul
    (contDiff_const.add ((contDiff_id.sub contDiff_const).div_const _))).add
      (contDiff_rise.mul contDiff_id)

theorem contDiff_bandProfile : ContDiff ℝ ∞ bandProfile :=
  ((contDiff_const.sub contDiff_rise).mul (contDiff_id.div_const _)).add
    (contDiff_rise.mul (((contDiff_const.sub contDiff_rise).mul contDiff_bornGrowth).add
      (contDiff_rise.mul contDiff_shellProfile)))

theorem contDiff_strandProfile : ContDiff ℝ ∞ strandProfile :=
  ((contDiff_const.sub contDiff_rise).mul (contDiff_id.div_const _)).add
    (contDiff_rise.mul contDiff_shellProfile)

theorem shellProfile_of_le {ρ : ℝ} (h : ρ ≤ 1) : shellProfile ρ = 1 + (ρ - 1) / 16 := by
  rw [shellProfile, rise_eq_zero one_pos h]; ring

theorem shellProfile_of_ge {ρ : ℝ} (h : 2 ≤ ρ) : shellProfile ρ = ρ := by
  rw [shellProfile, rise_eq_one one_pos (by linarith)]; ring

/-- The derivative of a blend of two increasing functions is positive where the second is the
larger one. -/
private theorem blend_deriv_pos {c c' f f' g g' : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hc' : 0 ≤ c')
    (hf : 0 < f') (hg : 0 < g') (hfg : c' ≠ 0 → f ≤ g) :
    0 < (1 - c) * f' + c * g' + c' * (g - f) := by
  have h1 : 0 < (1 - c) * f' + c * g' := by
    rcases hc.1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [hc.2]) hf.le) (mul_pos h hg)
    · rw [← h]; simpa using hf
  rcases eq_or_ne c' 0 with h | h
  · rw [h]; simpa using h1
  · linarith [mul_nonneg hc' (sub_nonneg.2 (hfg h))]

private theorem hasDerivAt_blend {c f g : ℝ → ℝ} {c' f' g' x : ℝ} (hc : HasDerivAt c c' x)
    (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun y => (1 - c y) * f y + c y * g y)
      ((1 - c x) * f' + c x * g' + c' * (g x - f x)) x :=
  (((hc.const_sub 1).mul hf).add (hc.mul hg)).congr_deriv (by ring)

private theorem hasDerivAt_rise {a w x : ℝ} : HasDerivAt (rise a w) (deriv (rise a w) x) x :=
  (contDiff_rise.differentiable (by simp) x).hasDerivAt

/-- Where a step moves it is strictly between its ends. -/
theorem mem_Ioo_of_deriv_rise {a w x : ℝ} (hw : 0 < w) (h : deriv (rise a w) x ≠ 0) :
    x ∈ Icc a (a + w) := by
  constructor <;> by_contra hc <;> rw [not_le] at hc <;> apply h
  · have e : rise a w =ᶠ[𝓝 x] fun _ => (0 : ℝ) := Filter.eventually_of_mem (Iio_mem_nhds hc)
      fun y hy => rise_eq_zero hw (le_of_lt hy)
    rw [e.deriv_eq, deriv_const]
  · have e : rise a w =ᶠ[𝓝 x] fun _ => (1 : ℝ) := Filter.eventually_of_mem (Ioi_mem_nhds hc)
      fun y hy => rise_eq_one hw (le_of_lt hy)
    rw [e.deriv_eq, deriv_const]

theorem deriv_bornGrowth_pos (ρ : ℝ) : 0 < deriv bornGrowth ρ := by
  have h : HasDerivAt bornGrowth (1 * (1 + 7 / 24 * rise (3 / 5) (3 / 25) ρ) +
      ρ * (7 / 24 * deriv (rise (3 / 5) (3 / 25)) ρ)) ρ :=
    (hasDerivAt_id ρ).mul ((hasDerivAt_rise.const_mul _).const_add 1)
  rw [h.deriv]
  have h0 := (rise_mem_Icc (a := 3 / 5) (w := 3 / 25) (u := ρ)).1
  rcases eq_or_ne (deriv (rise (3 / 5) (3 / 25)) ρ) 0 with e | e
  · rw [e]; linarith
  · have := (mem_Ioo_of_deriv_rise (by norm_num) e).1
    have := deriv_rise_nonneg (a := 3 / 5) (w := 3 / 25) (u := ρ) (by norm_num)
    positivity

theorem deriv_shellProfile_pos (ρ : ℝ) : 0 < deriv shellProfile ρ := by
  have hl : HasDerivAt (fun y : ℝ => 1 + (y - 1) / 16) (1 / 16) ρ := by
    simpa using (((hasDerivAt_id ρ).sub_const 1).div_const 16).const_add 1
  rw [show shellProfile = fun y => (1 - rise 1 1 y) * (1 + (y - 1) / 16) + rise 1 1 y * y from rfl,
    (hasDerivAt_blend (g := fun y => y) (hasDerivAt_rise (a := 1) (w := 1)) hl
      (hasDerivAt_id ρ)).deriv]
  refine blend_deriv_pos rise_mem_Icc (deriv_rise_nonneg one_pos) (by norm_num) one_pos fun h => ?_
  have := (mem_Ioo_of_deriv_rise one_pos h).1
  show 1 + (ρ - 1) / 16 ≤ ρ
  linarith

theorem deriv_strandProfile_pos (ρ : ℝ) : 0 < deriv strandProfile ρ := by
  have hl : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) ρ := (hasDerivAt_id ρ).div_const 2
  have hs := (contDiff_shellProfile.differentiable (by simp) ρ).hasDerivAt
  rw [show strandProfile = fun y => (1 - rise (19 / 20) (1 / 20) y) * (y / 2) +
      rise (19 / 20) (1 / 20) y * shellProfile y from rfl,
    (hasDerivAt_blend (hasDerivAt_rise (a := 19 / 20) (w := 1 / 20)) hl hs).deriv]
  refine blend_deriv_pos rise_mem_Icc (deriv_rise_nonneg (by norm_num)) (by norm_num)
    (deriv_shellProfile_pos ρ) fun h => ?_
  obtain ⟨h1, h2⟩ := mem_Ioo_of_deriv_rise (by norm_num) h
  rw [shellProfile_of_le (by linarith)]
  linarith

theorem deriv_bandProfile_pos (ρ : ℝ) : 0 < deriv bandProfile ρ := by
  have hl : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) ρ := (hasDerivAt_id ρ).div_const 2
  have hg := (contDiff_bornGrowth.differentiable (by simp) ρ).hasDerivAt
  have hs := (contDiff_shellProfile.differentiable (by simp) ρ).hasDerivAt
  rw [show bandProfile = fun y => (1 - rise (1 / 2) (1 / 10) y) * (y / 2) + rise (1 / 2) (1 / 10) y *
      ((1 - rise (3 / 4) (1 / 100) y) * bornGrowth y + rise (3 / 4) (1 / 100) y * shellProfile y)
      from rfl,
    (hasDerivAt_blend (hasDerivAt_rise (a := 1 / 2) (w := 1 / 10)) hl
      (hasDerivAt_blend (hasDerivAt_rise (a := 3 / 4) (w := 1 / 100)) hg hs)).deriv]
  refine blend_deriv_pos rise_mem_Icc (deriv_rise_nonneg (by norm_num)) (by norm_num)
    (blend_deriv_pos rise_mem_Icc (deriv_rise_nonneg (by norm_num)) (deriv_bornGrowth_pos ρ)
      (deriv_shellProfile_pos ρ) fun h => ?_) fun h => ?_
  · obtain ⟨h1, h2⟩ := mem_Ioo_of_deriv_rise (by norm_num) h
    rw [shellProfile_of_le (by linarith), bornGrowth_of_ge (by linarith)]
    linarith
  · obtain ⟨h1, h2⟩ := mem_Ioo_of_deriv_rise (by norm_num) h
    rw [rise_eq_zero (a := 3 / 4) (by norm_num) (by linarith), bornGrowth_of_le (by linarith)]
    linarith

theorem isBallProfile_bandProfile : IsBallProfile bandProfile where
  contDiff := contDiff_bandProfile
  deriv_pos := deriv_bandProfile_pos
  eq_half ρ h := by rw [bandProfile, rise_eq_zero (by norm_num) h]; ring
  one := by
    rw [bandProfile, rise_eq_one (by norm_num) (by norm_num),
      rise_eq_one (a := 3 / 4) (by norm_num) (by norm_num), shellProfile_of_le le_rfl]
    ring
  eq_self ρ h := by
    rw [bandProfile, rise_eq_one (by norm_num) (by linarith),
      rise_eq_one (a := 3 / 4) (by norm_num) (by linarith), shellProfile_of_ge h]
    ring

theorem strandProfile_eq_half {ρ : ℝ} (h : ρ ≤ 19 / 20) : strandProfile ρ = ρ / 2 := by
  rw [strandProfile, rise_eq_zero (by norm_num) h]; ring

theorem isBallProfile_strandProfile : IsBallProfile strandProfile where
  contDiff := contDiff_strandProfile
  deriv_pos := deriv_strandProfile_pos
  eq_half ρ h := strandProfile_eq_half (by linarith)
  one := by
    rw [strandProfile, rise_eq_one (by norm_num) (by norm_num), shellProfile_of_le le_rfl]
    ring
  eq_self ρ h := by
    rw [strandProfile, rise_eq_one (by norm_num) (by linarith), shellProfile_of_ge h]
    ring

theorem bandProfile_eq_growth {ρ : ℝ} (h1 : 3 / 5 ≤ ρ) (h2 : ρ ≤ 3 / 4) :
    bandProfile ρ = bornGrowth ρ := by
  rw [bandProfile, rise_eq_one (by norm_num) (by linarith),
    rise_eq_zero (a := 3 / 4) (by norm_num) h2]
  ring

theorem le_bandProfile {ρ : ℝ} (h1 : 3 / 4 ≤ ρ) (h2 : ρ ≤ 1) : 31 / 32 ≤ bandProfile ρ := by
  rw [bandProfile, rise_eq_one (by norm_num) (by linarith)]
  obtain ⟨s0, s1⟩ := rise_mem_Icc (a := 3 / 4) (w := 1 / 100) (u := ρ)
  rw [bornGrowth_of_ge (by linarith), shellProfile_of_le h2]
  set s := rise (3 / 4) (1 / 100) ρ
  have a := mul_le_mul_of_nonneg_left (show (31 / 32 : ℝ) ≤ 31 / 24 * ρ by linarith)
    (sub_nonneg.2 s1)
  have b := mul_le_mul_of_nonneg_left (show (31 / 32 : ℝ) ≤ 1 + (ρ - 1) / 16 by linarith) s0
  linarith

/-- **The band is straightened**: the moved radius has the depth of the born pair. -/
theorem bornBend_bandProfile {ρ : ℝ} (h1 : 3 / 5 ≤ ρ) (h2 : ρ ≤ 1) :
    bornBend (4 * (1 - bandProfile ρ)) = bornBend (4 * (1 - bornGrowth ρ)) := by
  rcases le_total ρ (3 / 4) with h | h
  · rw [bandProfile_eq_growth h1 h]
  · rw [bornBend_eq_zero (by linarith [le_bandProfile h h2]),
      bornBend_eq_zero (by rw [bornGrowth_of_ge (by linarith)]; linarith)]

end Lasagna.TwistModel

end
