/-
The circles through the bands `V` of the band model and their collars.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Frames.Proofs.Bands.Regions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The cores of the band model

For every `s` the line of height `s` in the band `V i` is closed by a segment in the disc to a
circle.  These circles fill a ribbon; the circle of height `1 / 2` is the core of the handle.
The cores are disjoint, and the ribbon of one handle meets the cores in its middle circle only.

## Main definitions

* `FloerTheory.AbsoluteGrading.Bands.ribbon g i`: the ribbon, as a map of the annulus.
* `FloerTheory.AbsoluteGrading.Bands.cores g`: the union of the middle circles.

## Main results

* `FloerTheory.AbsoluteGrading.Bands.injective_ribbon`: the ribbon is embedded.
* `FloerTheory.AbsoluteGrading.Bands.ribbon_mem_cores_iff`: it meets the cores in its middle.
* `FloerTheory.AbsoluteGrading.Bands.disc_mem_cores_iff`, `bandV_mem_cores_iff`,
  `bandH_notMem_cores`: the cores in the disc and in the bands.
-/

open Set Function Metric Real Surface.BandModel

noncomputable section

namespace FloerTheory.AbsoluteGrading.Bands

variable {g : ℕ}

/-- The point of parameter `τ` on the segment in the disc that closes the line of height `s` of
the band `V i`. -/
def segPoint (g : ℕ) (i : Fin g) (s τ : ℝ) : ℂ :=
  (Circle.exp (capAngle g i) : ℂ) *
    ⟨cos ((3 / 2 + s) * step g), sin ((3 / 2 + s) * step g) * τ⟩

/-- The segment point depends continuously on both parameters. -/
theorem continuous_segPoint (i : Fin g) :
    Continuous fun p : ℝ × ℝ => segPoint g i p.1 p.2 := by
  simp only [segPoint, Complex.mk_eq_add_mul_I]
  fun_prop

/-- At the middle height the segment is the chord. -/
theorem segPoint_half (i : Fin g) (τ : ℝ) : segPoint g i (1 / 2) τ = chordPoint g i τ := by
  norm_num [segPoint, chordPoint]

/-- The radius of a line of a band is an angle between `0` and `π`. -/
theorem radius_mem (hg : 0 < g) (s : unitInterval) :
    0 < (3 / 2 + (s : ℝ)) * step g ∧ (3 / 2 + (s : ℝ)) * step g < π := by
  constructor <;> nlinarith [step_pos hg, step_le_pi_div_four hg, s.2.1, s.2.2, pi_pos]

/-- The value of the affine function of the cap on the segment. -/
theorem chordSide_segPoint (i : Fin g) (s τ : ℝ) :
    chordSide g i (segPoint g i s τ) + cos (2 * step g) = cos ((3 / 2 + s) * step g) := by
  simp only [chordSide, segPoint, Circle.coe_exp, Complex.mul_re, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination cos ((3 / 2 + s) * step g) * cos_sq_add_sin_sq (capAngle g i)

/-- The norm of a segment point. -/
theorem sq_norm_segPoint (i : Fin g) (s τ : ℝ) :
    ‖segPoint g i s τ‖ ^ 2 = 1 - sin ((3 / 2 + s) * step g) ^ 2 * (1 - τ ^ 2) := by
  rw [segPoint, norm_mul, Circle.norm_coe, one_mul, Complex.sq_norm, Complex.normSq_apply]
  linear_combination cos_sq_add_sin_sq ((3 / 2 + s) * step g)

/-- The segment lies in the disc. -/
theorem norm_segPoint_le (i : Fin g) (s : ℝ) {τ : ℝ} (h : |τ| ≤ 1) : ‖segPoint g i s τ‖ ≤ 1 := by
  have hτ : τ ^ 2 ≤ 1 := by nlinarith [sq_abs τ, abs_nonneg τ]
  have := mul_nonneg (sq_nonneg (sin ((3 / 2 + s) * step g))) (sub_nonneg.2 hτ)
  nlinarith [sq_norm_segPoint i s τ, norm_nonneg (segPoint g i s τ)]

/-- The inner points of the segment lie in the open disc. -/
theorem norm_segPoint_lt (i : Fin g) (s : unitInterval) {τ : ℝ} (h : τ ^ 2 < 1) :
    ‖segPoint g i s τ‖ < 1 := by
  have hs := sin_pos_of_pos_of_lt_pi (radius_mem i.pos s).1 (radius_mem i.pos s).2
  have := mul_pos (pow_pos hs 2) (sub_pos.2 h)
  nlinarith [sq_norm_segPoint i s τ, norm_nonneg (segPoint g i s τ)]

/-- The parameters are determined by the segment point. -/
theorem eq_of_segPoint_eq (i : Fin g) {s s' : unitInterval} {τ τ' : ℝ}
    (h : segPoint g i s τ = segPoint g i s' τ') : s = s' ∧ τ = τ' := by
  have h' := mul_left_cancel₀ (Circle.coe_ne_zero _) h
  have hg := i.pos
  have hr : (3 / 2 + (s : ℝ)) * step g = (3 / 2 + (s' : ℝ)) * step g :=
    injOn_cos ⟨(radius_mem hg s).1.le, (radius_mem hg s).2.le⟩
      ⟨(radius_mem hg s').1.le, (radius_mem hg s').2.le⟩ (congrArg Complex.re h' : _)
  have hs : s = s' := Subtype.ext (by linarith [mul_right_cancel₀ (step_pos hg).ne' hr])
  subst hs
  exact ⟨rfl, mul_left_cancel₀
    (sin_pos_of_pos_of_lt_pi (radius_mem hg s).1 (radius_mem hg s).2).ne'
    (congrArg Complex.im h')⟩

/-- The segment ends at the sides of the band. -/
theorem bandV_side_eq (i : Fin g) (s : unitInterval) :
    bandV g i (s, 0) = (segPoint g i s (-1), 0) ∧ bandV g i (s, 1) = (segPoint g i s 1, 0) := by
  have key : ∀ φ : ℝ, (Circle.exp (capAngle g i + φ) : ℂ) =
      (Circle.exp (capAngle g i) : ℂ) * ⟨cos φ, sin φ⟩ := fun φ => by
    have h : (Circle.exp φ : ℂ) = ⟨cos φ, sin φ⟩ := Complex.ext
      (by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re])
      (by rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im])
    rw [Circle.exp_add, Circle.coe_mul, h]
  constructor
  · refine Prod.ext ?_ (bandHeight_zero g s)
    show (Circle.exp (bandAngle g (step g * (8 * i + 9 / 2)) (s, 0)) : ℂ) = _
    rw [bandAngle_zero, show step g * (8 * (i : ℝ) + 9 / 2) - (3 / 2 + (s : ℝ)) * step g =
      capAngle g i + -((3 / 2 + (s : ℝ)) * step g) from sub_eq_add_neg _ _, key]
    simp [segPoint]
  · refine Prod.ext ?_ (bandHeight_one g s)
    show (Circle.exp (bandAngle g (step g * (8 * i + 9 / 2)) (s, 1)) : ℂ) = _
    rw [bandAngle_one, show step g * (8 * (i : ℝ) + 9 / 2) + (3 / 2 + (s : ℝ)) * step g =
      capAngle g i + (3 / 2 + (s : ℝ)) * step g from rfl, key]
    simp [segPoint]

/-- The height in the band of a point of the upper half of the circle. -/
def bandTime (z : Circle) : unitInterval :=
  ⟨arccos (z : ℂ).re / π, div_nonneg (arccos_nonneg _) pi_pos.le,
    (div_le_one pi_pos).2 (arccos_le_pi _)⟩

/-- The height is continuous. -/
theorem continuous_bandTime : Continuous bandTime := by
  unfold bandTime
  exact Continuous.subtype_mk (by fun_prop) _

/-- The first coordinate of a point of the circle is at most one in absolute value. -/
theorem abs_re_le_one (z : Circle) : |(z : ℂ).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (Circle.norm_coe z).le

/-- The real point `1` of the circle has height `0`, the point `-1` height `1`. -/
theorem bandTime_of_im_eq_zero {z : Circle} (h : (z : ℂ).im = 0) :
    bandTime z = 0 ∧ (z : ℂ).re = 1 ∨ bandTime z = 1 ∧ (z : ℂ).re = -1 := by
  have h1 := Circle.normSq_coe z
  rw [Complex.normSq_apply, h] at h1
  rcases mul_self_eq_one_iff.1 (by linarith : (z : ℂ).re * (z : ℂ).re = 1) with h2 | h2
  · exact .inl ⟨Subtype.ext (by simp [bandTime, h2]), h2⟩
  · exact .inr ⟨Subtype.ext (by simp [bandTime, h2, pi_pos.ne']), h2⟩

/-- **The ribbon of the handle `i`**: the upper half of each circle runs up through the band
`V i`, the lower half back through the disc. -/
def ribbon (g : ℕ) (i : Fin g) : C(Circle × unitInterval, ℂ × ℝ) :=
  ⟨fun p => if 0 ≤ (p.1 : ℂ).im then bandV g i (p.2, bandTime p.1)
      else (segPoint g i p.2 (-(p.1 : ℂ).re), 0), by
    refine Continuous.if (fun p hp => ?_)
      ((bandV g i).continuous.comp
        (continuous_snd.prodMk (continuous_bandTime.comp continuous_fst)))
      (((continuous_segPoint i).comp (by fun_prop : Continuous fun p : Circle × unitInterval =>
        (((p.2 : ℝ)), -(p.1 : ℂ).re))).prodMk continuous_const)
    have h0 : (p.1 : ℂ).im = 0 := (frontier_le_subset_eq continuous_const
      (by fun_prop : Continuous fun p : Circle × unitInterval => (p.1 : ℂ).im) hp).symm
    rcases bandTime_of_im_eq_zero h0 with ⟨ht, hre⟩ | ⟨ht, hre⟩
    · show bandV g i (p.2, bandTime p.1) = _
      rw [ht, hre, (bandV_side_eq i p.2).1]
    · show bandV g i (p.2, bandTime p.1) = _
      rw [ht, hre, neg_neg, (bandV_side_eq i p.2).2]⟩

/-- The ribbon over the upper half of the circle. -/
theorem ribbon_of_im_nonneg (i : Fin g) {z : Circle} (h : 0 ≤ (z : ℂ).im) (s : unitInterval) :
    ribbon g i (z, s) = bandV g i (s, bandTime z) :=
  if_pos h

/-- The ribbon over the lower half of the circle. -/
theorem ribbon_of_im_neg (i : Fin g) {z : Circle} (h : (z : ℂ).im < 0) (s : unitInterval) :
    ribbon g i (z, s) = (segPoint g i s (-(z : ℂ).re), 0) :=
  if_neg (not_le.2 h)

/-- Off the real axis the first coordinate is strictly between `-1` and `1`. -/
theorem sq_re_lt_one {z : Circle} (h : (z : ℂ).im < 0) : (-(z : ℂ).re) ^ 2 < 1 := by
  have h1 := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h1
  nlinarith

/-- A point of a band `V` is no inner point of the disc. -/
theorem segPoint_ne_bandV (i j : Fin g) (s : unitInterval) (p : unitInterval × unitInterval)
    {τ : ℝ} (h : τ ^ 2 < 1) : (segPoint g i s τ, (0 : ℝ)) ≠ bandV g j p := fun he => by
  have h1 : ‖(bandV g j p).1‖ = 1 := Circle.norm_coe _
  rw [← he] at h1
  exact (norm_segPoint_lt i s h).ne h1

/-- **The ribbon is embedded.** -/
theorem injective_ribbon (g : ℕ) (i : Fin g) : Injective (ribbon g i) := by
  rintro ⟨z, s⟩ ⟨z', s'⟩ h
  rcases le_or_gt 0 (z : ℂ).im with hz | hz <;> rcases le_or_gt 0 (z' : ℂ).im with hz' | hz'
  · rw [ribbon_of_im_nonneg i hz, ribbon_of_im_nonneg i hz'] at h
    obtain ⟨hs, ht⟩ := Prod.mk.inj (injective_bandV g i h)
    have hre : (z : ℂ).re = (z' : ℂ).re := arccos_inj (neg_le_of_abs_le (abs_re_le_one z))
      (le_of_abs_le (abs_re_le_one z)) (neg_le_of_abs_le (abs_re_le_one z'))
      (le_of_abs_le (abs_re_le_one z'))
      |>.1 (by simpa [bandTime, pi_pos.ne'] using congrArg Subtype.val ht)
    have him : (z : ℂ).im = (z' : ℂ).im := by
      have h1 := Circle.normSq_coe z
      have h2 := Circle.normSq_coe z'
      rw [Complex.normSq_apply] at h1 h2
      rw [← pow_left_inj₀ hz hz' two_ne_zero]
      rw [hre] at h1
      nlinarith
    exact Prod.ext (Circle.ext (Complex.ext hre him)) hs
  · rw [ribbon_of_im_nonneg i hz, ribbon_of_im_neg i hz'] at h
    exact absurd h.symm (segPoint_ne_bandV i i s' _ (sq_re_lt_one hz'))
  · rw [ribbon_of_im_neg i hz, ribbon_of_im_nonneg i hz'] at h
    exact absurd h (segPoint_ne_bandV i i s _ (sq_re_lt_one hz))
  · rw [ribbon_of_im_neg i hz, ribbon_of_im_neg i hz'] at h
    obtain ⟨hs, hτ⟩ := eq_of_segPoint_eq i (Prod.mk.inj h).1
    have hre : (z : ℂ).re = (z' : ℂ).re := neg_injective hτ
    have him : (z : ℂ).im = (z' : ℂ).im := by
      have h1 := Circle.normSq_coe z
      have h2 := Circle.normSq_coe z'
      rw [Complex.normSq_apply] at h1 h2
      rw [hre] at h1
      nlinarith
    exact Prod.ext (Circle.ext (Complex.ext hre him)) hs

/-- The disc lies in the model. -/
theorem mk_mem_carrier (g : ℕ) {w : ℂ} (hw : ‖w‖ ≤ 1) : (w, (0 : ℝ)) ∈ carrier g :=
  .inl ⟨⟨w, mem_closedBall_zero_iff.2 hw⟩, rfl⟩

/-- The bands `V` lie in the model. -/
theorem bandV_mem_carrier (g : ℕ) (i : Fin g) (p : unitInterval × unitInterval) :
    bandV g i p ∈ carrier g :=
  .inr (mem_iUnion.2 ⟨.inl i.rev, p, by simp [band]⟩)

/-- The bands `H` lie in the model. -/
theorem bandH_mem_carrier (g : ℕ) (i : Fin g) (p : unitInterval × unitInterval) :
    bandH g i p ∈ carrier g :=
  .inr (mem_iUnion.2 ⟨.inr i.rev, p, by simp [band]⟩)

/-- The ribbon lies in the model. -/
theorem ribbon_mem_carrier (g : ℕ) (i : Fin g) (p : Circle × unitInterval) :
    ribbon g i p ∈ carrier g := by
  obtain ⟨z, s⟩ := p
  rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · exact ribbon_of_im_nonneg i hz s ▸ bandV_mem_carrier g i _
  · exact ribbon_of_im_neg i hz s ▸
      mk_mem_carrier g (norm_segPoint_le i _ (by rw [abs_neg]; exact abs_re_le_one z))

/-- The middle height. -/
def middle : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- **The cores**: the middle circles of all ribbons. -/
def cores (g : ℕ) : Set (ℂ × ℝ) := ⋃ i, range fun z => ribbon g i (z, middle)

/-- **The cores in the disc** are the chords. -/
theorem disc_mem_cores_iff {w : ℂ} (hw : ‖w‖ ≤ 1) :
    (w, (0 : ℝ)) ∈ cores g ↔ ∃ i, chordSide g i w = 0 := by
  constructor
  · intro h
    obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
    refine ⟨i, ?_⟩
    rcases le_or_gt 0 (z : ℂ).im with h0 | h0
    · simp only [ribbon_of_im_nonneg i h0] at hz
      have hh : bandHeight g (middle, bandTime z) = 0 := congrArg Prod.snd hz
      have ht := (bandHeight_eq_zero_iff i.pos _).1 hh
      obtain rfl : (bandV g i (middle, bandTime z)).1 = w := congrArg Prod.fst hz
      exact (chordSide_bandV_self i middle ht).2.2 rfl
    · simp only [ribbon_of_im_neg i h0] at hz
      obtain rfl : segPoint g i middle (-(z : ℂ).re) = w := congrArg Prod.fst hz
      rw [show ((middle : unitInterval) : ℝ) = 1 / 2 from rfl, segPoint_half]
      exact (chordPoint_mem i).1
  · rintro ⟨i, hi⟩
    obtain ⟨τ, hτ, rfl⟩ := exists_chordPoint_eq i hw hi
    obtain ⟨hτ1, hτ2⟩ := abs_le.1 hτ
    rcases hτ2.eq_or_lt with rfl | hlt
    · refine mem_iUnion.2 ⟨i, ⟨Circle.exp π, ?_⟩⟩
      show ribbon g i (_, middle) = _
      rw [ribbon_of_im_nonneg i (by simp), show bandTime (Circle.exp π) = 1 from
        Subtype.ext (by simp [bandTime, pi_pos.ne']), (bandV_side_eq i middle).2,
        show ((middle : unitInterval) : ℝ) = 1 / 2 from rfl, segPoint_half]
    rcases hτ1.eq_or_lt with rfl | hgt
    · refine mem_iUnion.2 ⟨i, ⟨1, ?_⟩⟩
      show ribbon g i (1, middle) = _
      rw [ribbon_of_im_nonneg i (by simp), show bandTime 1 = 0 from
        Subtype.ext (by simp [bandTime]), (bandV_side_eq i middle).1,
        show ((middle : unitInterval) : ℝ) = 1 / 2 from rfl, segPoint_half]
    have hpos : 0 < 1 - τ ^ 2 := by nlinarith
    let z : Circle := ⟨⟨-τ, -√(1 - τ ^ 2)⟩, mem_sphere_zero_iff_norm.2 (by
      rw [Complex.norm_def, Complex.normSq_mk, neg_mul_neg, neg_mul_neg,
        Real.mul_self_sqrt hpos.le]
      simp [sq])⟩
    refine mem_iUnion.2 ⟨i, ⟨z, ?_⟩⟩
    show ribbon g i (z, middle) = _
    rw [ribbon_of_im_neg i (show -√(1 - τ ^ 2) < 0 from neg_lt_zero.2 (Real.sqrt_pos.2 hpos)),
      show ((middle : unitInterval) : ℝ) = 1 / 2 from rfl, segPoint_half]
    simp [z]

/-- A point of the band `V i` is on a core exactly when it is on the middle line. -/
theorem bandV_mem_cores_iff {i : Fin g} {p : unitInterval × unitInterval} :
    bandV g i p ∈ cores g ↔ p.1 = middle := by
  constructor
  · intro h
    obtain ⟨j, z, hz⟩ := mem_iUnion.1 h
    rcases le_or_gt 0 (z : ℂ).im with h0 | h0
    · simp only [ribbon_of_im_nonneg j h0] at hz
      exact (congrArg Prod.fst (eq_of_bandV_eq hz).2).symm
    · simp only [ribbon_of_im_neg j h0] at hz
      exact absurd hz (segPoint_ne_bandV j i middle p (sq_re_lt_one h0))
  · intro h
    let z : Circle := Circle.exp (π * p.2)
    have hre : (z : ℂ).re = cos (π * p.2) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have him : (z : ℂ).im = sin (π * p.2) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have h0 : (0 : ℝ) ≤ π * p.2 := mul_nonneg pi_pos.le p.2.2.1
    have h1 : π * (p.2 : ℝ) ≤ π := by nlinarith [pi_pos, p.2.2.2]
    refine mem_iUnion.2 ⟨i, ⟨z, ?_⟩⟩
    show ribbon g i (z, middle) = _
    rw [ribbon_of_im_nonneg i (him ▸ sin_nonneg_of_nonneg_of_le_pi h0 h1), ← h]
    refine congrArg _ (Prod.ext rfl (Subtype.ext ?_))
    show arccos (z : ℂ).re / π = p.2
    rw [hre, arccos_cos h0 h1, mul_div_cancel_left₀ _ pi_pos.ne']

/-- The bands `H` miss the cores. -/
theorem bandH_notMem_cores (i : Fin g) (p : unitInterval × unitInterval) :
    bandH g i p ∉ cores g := by
  intro h
  obtain ⟨j, z, hz⟩ := mem_iUnion.1 h
  rcases le_or_gt 0 (z : ℂ).im with h0 | h0
  · simp only [ribbon_of_im_nonneg j h0] at hz
    exact (disjoint_range_bandH_bandV g i j).le_bot ⟨mem_range_self p, ⟨_, hz⟩⟩
  · simp only [ribbon_of_im_neg j h0] at hz
    have h1 := norm_bandH_fst g i p
    rw [← (congrArg Prod.fst hz : _ = (bandH g i p).1)] at h1
    linarith [norm_segPoint_lt j middle (sq_re_lt_one h0), bandHeight_nonneg g p]

/-- **The ribbon meets the cores in its middle circle.** -/
theorem ribbon_mem_cores_iff {i : Fin g} {z : Circle} {s : unitInterval} :
    ribbon g i (z, s) ∈ cores g ↔ s = middle := by
  refine ⟨fun h => ?_, fun h => h ▸ mem_iUnion.2 ⟨i, z, rfl⟩⟩
  rcases le_or_gt 0 (z : ℂ).im with hz | hz
  · exact bandV_mem_cores_iff.1 (ribbon_of_im_nonneg i hz s ▸ h)
  · rw [ribbon_of_im_neg i hz] at h
    have hn := norm_segPoint_le i (s : ℝ) (τ := -(z : ℂ).re)
      (by rw [abs_neg]; exact abs_re_le_one z)
    obtain ⟨j, hj⟩ := (disc_mem_cores_iff hn).1 h
    have hv := chordSide_segPoint i (s : ℝ) (-(z : ℂ).re)
    have hg := i.pos
    rcases eq_or_ne j i with rfl | hne
    · have hr : (3 / 2 + (s : ℝ)) * step g = (2 * step g) :=
        injOn_cos ⟨(radius_mem hg s).1.le, (radius_mem hg s).2.le⟩
          ⟨by linarith [step_pos hg], by linarith [step_le_pi_div_four hg, pi_pos]⟩ (by linarith)
      refine Subtype.ext ?_
      show (s : ℝ) = 1 / 2
      linarith [mul_right_cancel₀ (step_pos hg).ne' hr]
    · have hσ8 := step_le_pi_div_eight hne
      have hσ := step_pos hg
      have hle : cos (5 / 2 * step g) ≤ cos ((3 / 2 + (s : ℝ)) * step g) :=
        cos_le_cos_of_nonneg_of_le_pi (radius_mem hg s).1.le (by nlinarith [pi_pos])
          (by nlinarith [s.2.2])
      have hle' : cos (5 / 2 * step g) ≤ cos (2 * step g) :=
        cos_le_cos_of_nonneg_of_le_pi (by linarith) (by nlinarith [pi_pos]) (by linarith)
      linarith [chordSide_add_lt hne (r := 5 / 2) (by norm_num) le_rfl hn (by linarith)]

end FloerTheory.AbsoluteGrading.Bands
