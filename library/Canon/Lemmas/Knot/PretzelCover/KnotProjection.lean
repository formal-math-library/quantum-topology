/-
The vertical projection of the branch set of a pretzel cover.
-/
import Canon.Lemmas.Knot.PretzelCover.KnotCurve

/-!
# The projection of the branch set

Seen from the pole `(0, 0, 0, 1)` the curve of the branch set has plane polar coordinates
`(curveRadius, curveAngle)` and the height `curveHeight`.  For small `σ` it is immersed in the
plane and its only double points lie in the bands, where the two strands of a band meet at the
same parameter `a` with the same longitude and opposite heights.

## Main results

* `Knot.PretzelCover.curve_double_point`: the double points of the projection.
* `Knot.PretzelCover.curve_injective`: the curve is embedded.
* `Knot.PretzelCover.velocity_ne_zero`: the projection is immersed.
-/

open Real Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Knot.PretzelCover

/-- The distance of the projected curve from the axis. -/
def curveRadius (σ : ℝ) (p : Fin 3 → ℤ) (x : ℝ) : ℝ :=
  stereoRadius (curveShift σ p x) (curveParam x)

/-- The first plane coordinate of the projected curve. -/
def curveX (σ : ℝ) (p : Fin 3 → ℤ) (x : ℝ) : ℝ := curveRadius σ p x * cos (curveAngle p x)

/-- The second plane coordinate of the projected curve. -/
def curveY (σ : ℝ) (p : Fin 3 → ℤ) (x : ℝ) : ℝ := curveRadius σ p x * sin (curveAngle p x)

/-- The height of the projected curve. -/
def curveHeight (σ : ℝ) (p : Fin 3 → ℤ) (x : ℝ) : ℝ :=
  stereoHeight (curveShift σ p x) (curveParam x)

variable {σ : ℝ} {p : Fin 3 → ℤ}

theorem sq_curveShift_lt (hσ : |σ| ≤ 1) (x : ℝ) : curveShift σ p x ^ 2 < 1 := by
  rw [curveShift, segCoord, strandCoord_im]
  rcases segDir_eq (segIndex x) with e | e <;> rw [e] <;>
    simpa [mul_pow] using sq_mul_halfHeight_lt hσ (p (segBand (segIndex x)))
      (segParam (segIndex x) (segOffset x))

theorem curveRadius_pos (hσ : |σ| ≤ 1) (x : ℝ) : 0 < curveRadius σ p x :=
  stereoRadius_pos (sq_curveShift_lt hσ x) (abs_curveParam_le x)

/-- The projection from the pole of the curve. -/
theorem stereoProj_curvePoint (σ : ℝ) (p : Fin 3 → ℤ) (x : ℝ) :
    stereoProj (curvePoint σ p x) =
      !₂[curveX σ p x, curveY σ p x, curveHeight σ p x] := by
  ext i
  fin_cases i <;>
    simp [stereoProj, curvePoint, outerPoint, curveX, curveY, curveHeight, curveRadius,
      stereoRadius, stereoHeight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im] <;> ring

theorem norm_curvePoint (hσ : |σ| ≤ 1) (x : ℝ) : ‖curvePoint σ p x‖ = 1 := by
  refine norm_outerPoint ?_ ?_
  · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sqrt_nonneg _), sq_sqrt (by linarith [sq_curveShift_lt (p := p) hσ x])]
    ring
  · rw [sq_sqrt (by linarith [(sq_le_one_iff_abs_le_one _).2 (abs_curveParam_le x)])]
    ring

theorem curvePoint_three_ne_one (hσ : |σ| ≤ 1) (x : ℝ) : curvePoint σ p x 3 ≠ 1 := by
  have h := stereoDenom_pos (sq_curveShift_lt (p := p) hσ x) (abs_curveParam_le x)
  simp only [curvePoint, outerPoint, Matrix.cons_val]
  linarith

theorem radius_eq_radiusAlong (x : ℝ) : curveRadius σ p x =
    radiusAlong σ (p (segBand (segIndex x))) (curveParam x) := by
  rw [curveRadius, radiusAlong, curveShift, segCoord, strandCoord_im]
  rcases segDir_eq (segIndex x) with e | e <;> rw [e] <;> simp [curveParam, stereoRadius_neg]

theorem neg_segDir_eq (n : ℤ) : -segDir n = 1 ∨ -segDir n = -1 := by
  rcases segDir_eq n with e | e <;> simp [e]

theorem norm_strandCoord_le (i : ℤ) {ε : ℝ} (a : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ‖strandCoord i ε a‖ ≤ 1 / 2 := by
  rw [strandCoord, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_div, abs_mul, abs_two, show |ε| = 1 by rcases hε with rfl | rfl <;> simp, one_mul,
    abs_of_nonneg ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (half_le_strandRadius a))]
  linarith [strandRadius_le_one a]

theorem radiusAlong_of_abs_eq_one {a : ℝ} (ha : |a| = 1) (i : ℤ) :
    radiusAlong σ i a = stereoRadius 0 a := by
  rw [radiusAlong, halfHeight_eq_zero _ (by rw [ha]; norm_num), mul_zero]

variable (hp : ∀ i, Odd (p i))
include hp

theorem contDiff_curveRadius (hσ : |σ| ≤ 1) : ContDiff ℝ ∞ (curveRadius σ p) :=
  contDiff_iff_contDiffAt.2 fun x =>
    ContDiffAt.comp (g := fun z : ℝ × ℝ => stereoRadius z.1 z.2)
      (f := fun y => (curveShift σ p y, curveParam y)) x
      (contDiffAt_stereoRadius (s := curveShift σ p x) (a := curveParam x)
        (sq_curveShift_lt hσ x) (abs_curveParam_le x))
      ((contDiff_curveShift hp σ).contDiffAt.prodMk (contDiff_curveParam hp).contDiffAt)

theorem contDiff_curveX (hσ : |σ| ≤ 1) : ContDiff ℝ ∞ (curveX σ p) :=
  (contDiff_curveRadius hp hσ).mul (contDiff_curveAngle hp).cos

theorem contDiff_curveY (hσ : |σ| ≤ 1) : ContDiff ℝ ∞ (curveY σ p) :=
  (contDiff_curveRadius hp hσ).mul (contDiff_curveAngle hp).sin

theorem contDiff_curveHeight (hσ : |σ| ≤ 1) : ContDiff ℝ ∞ (curveHeight σ p) := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge |segOffset x| (1 / 2) with h | h
  · have ha : curveParam x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (abs_segParam_lt h)
    have hs := (contDiff_curveShift hp σ).contDiffAt (x := x)
    have hα := (contDiff_curveParam hp).contDiffAt (x := x)
    exact (hs.mul ((contDiffAt_const.sub (hα.pow 2)).sqrt (by linarith))).div
      (contDiffAt_const.sub ((((contDiffAt_const.add (contDiffAt_const.mul (hs.pow 2))).sqrt
        (by positivity)).mul hα).div_const 2))
      (stereoDenom_pos (sq_curveShift_lt hσ x) (abs_curveParam_le x)).ne'
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [segment_near x, (continuousAt_const (y := (3 / 8 : ℝ))).eventually_lt
      (continuous_id'.sub continuous_const).abs.continuousAt
      (show (3 / 8 : ℝ) < |x - segIndex x * (2 * π / 3)| by rw [segOffset] at h; linarith)]
      with y hy hy'
    replace hy' : 3 / 8 < |y - segIndex x * (2 * π / 3)| := hy'
    rw [curveHeight, (curve_eq_segment hp hy).2.2, segCoord_im_eq_zero (le_of_lt hy'), mul_zero]
    simp [stereoHeight]

/-- Along a band the derivative of the distance is that along the strand times that of `a`. -/
theorem deriv_curveRadius (hσ : |σ| ≤ 1) (x : ℝ) :
    deriv (curveRadius σ p) x =
      deriv (radiusAlong σ (p (segBand (segIndex x)))) (curveParam x) *
        (segDir (segIndex x) * deriv strandParam (segOffset x)) := by
  set n := segIndex x with hn
  have hd : HasDerivAt (fun y => segParam n (y - n * (2 * π / 3)))
      (segDir n * deriv strandParam (segOffset x)) x := by
    have h := ((contDiff_strandParam.differentiable (by simp))
      (segOffset x)).hasDerivAt.comp_sub_const x (n * (2 * π / 3))
    exact h.const_mul (segDir n)
  have hr : HasDerivAt (radiusAlong σ (p (segBand n)))
      (deriv (radiusAlong σ (p (segBand n))) (curveParam x)) (curveParam x) :=
    ((ContDiffAt.comp (g := fun z : ℝ × ℝ => radiusAlong z.1 (p (segBand n)) z.2) (curveParam x)
      (contDiffAt_radiusAlong hσ _ (abs_curveParam_le x))
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasDerivAt
  refine ((HasDerivAt.comp (h := fun y => segParam n (y - n * (2 * π / 3))) x hr hd
    ).congr_of_eventuallyEq ?_).deriv
  filter_upwards [segment_near x] with y hy
  obtain ⟨ha, -, hs⟩ := curve_eq_segment hp hy
  rw [curveRadius, Function.comp_apply, radiusAlong, ha, hs, segCoord, strandCoord_im]
  rcases segDir_eq n with e | e <;> rw [← hn, e] <;> simp [stereoRadius_neg]

variable (hσ₁ : |σ| ≤ 1) (hinc : ∀ i a, |a| ≤ 1 → 0 < deriv (radiusAlong σ (p i)) a)
include hσ₁ hinc

omit hp in
theorem strictMonoOn_radiusAlong (i : Fin 3) :
    StrictMonoOn (radiusAlong σ (p i)) (Icc (-1) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun a ha => ?_) fun a ha => ?_
  · exact (ContDiffAt.comp (g := fun z : ℝ × ℝ => radiusAlong z.1 (p i) z.2) a
      (contDiffAt_radiusAlong hσ₁ _ (abs_le.2 ha))
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt
  · rw [interior_Icc] at ha
    exact hinc i a (abs_le.2 ⟨ha.1.le, ha.2.le⟩)

/-- The projection is immersed. -/
theorem velocity_ne_zero (x : ℝ) : deriv (curveX σ p) x ≠ 0 ∨ deriv (curveY σ p) x ≠ 0 := by
  have hr := ((contDiff_curveRadius hp hσ₁).differentiable (by simp) x).hasDerivAt
  have hθ := ((contDiff_curveAngle hp).differentiable (by simp) x).hasDerivAt
  have hX : HasDerivAt (curveX σ p) _ x := hr.mul hθ.cos
  have hY : HasDerivAt (curveY σ p) _ x := hr.mul hθ.sin
  by_contra hcon
  obtain ⟨h0, h1⟩ := not_or.1 hcon
  rw [not_not, hX.deriv] at h0
  rw [not_not, hY.deriv] at h1
  have hne : deriv (curveRadius σ p) x ≠ 0 ∨ deriv (curveAngle p) x ≠ 0 := by
    rcases lt_or_ge |segOffset x| (1 / 2) with h | h
    · refine Or.inl ?_
      rw [deriv_curveRadius hp hσ₁ x]
      refine mul_ne_zero (hinc _ _ (abs_curveParam_le x)).ne' (mul_ne_zero ?_
        (deriv_strandParam_pos h).ne')
      rcases segDir_eq (segIndex x) with e | e <;> simp [e]
    · refine Or.inr ?_
      have he : curveAngle p =ᶠ[𝓝 x] fun y => -y := by
        filter_upwards [segment_near x, (continuousAt_const (y := (7 / 16 : ℝ))).eventually_lt
          (continuous_id'.sub continuous_const).abs.continuousAt
          (show (7 / 16 : ℝ) < |x - segIndex x * (2 * π / 3)| by rw [segOffset] at h; linarith)]
          with y hy hy'
        replace hy' : 7 / 16 < |y - segIndex x * (2 * π / 3)| := hy'
        rw [(curve_eq_segment hp hy).2.1, segAngle_of_ge hp (le_of_lt hy')]
        ring
      rw [he.deriv_eq, deriv_neg]
      norm_num
  have hR := curveRadius_pos (p := p) hσ₁ x
  have e1 : deriv (curveRadius σ p) x = 0 := by
    linear_combination cos (curveAngle p x) * h0 + sin (curveAngle p x) * h1 -
      deriv (curveRadius σ p) x * sin_sq_add_cos_sq (curveAngle p x)
  have e2 : curveRadius σ p x * deriv (curveAngle p) x = 0 := by
    linear_combination cos (curveAngle p x) * h1 - sin (curveAngle p x) * h0 -
      curveRadius σ p x * deriv (curveAngle p) x * sin_sq_add_cos_sq (curveAngle p x)
  rcases hne with h | h
  · exact h e1
  · exact h ((mul_eq_zero.1 e2).resolve_left hR.ne')

/-- **The double points of the projection**: two strands of one band at the same parameter, on
the middle line of the band and at opposite heights. -/
theorem curve_double_point {x y : ℝ} (hX : curveX σ p x = curveX σ p y)
    (hY : curveY σ p x = curveY σ p y) :
    (∃ k : ℤ, y = x + k * (4 * π)) ∨
      (|segOffset x| < 1 / 2 ∧ segOffset y = -segOffset x ∧
        (∃ m : ℤ, segIndex y = segIndex x + 3 + 6 * m) ∧
        cos (p (segBand (segIndex x)) * π * twistShare (curveParam x)) = 0 ∧
        curveHeight σ p y = -curveHeight σ p x) := by
  have hπ := pi_gt_three
  have hRx := curveRadius_pos (p := p) hσ₁ x
  have hRy := curveRadius_pos (p := p) hσ₁ y
  simp only [curveX, curveY] at hX hY
  have hR : curveRadius σ p x = curveRadius σ p y := by
    refine (sq_eq_sq₀ hRx.le hRy.le).1 ?_
    linear_combination (curveRadius σ p x * cos (curveAngle p x) +
      curveRadius σ p y * cos (curveAngle p y)) * hX +
      (curveRadius σ p x * sin (curveAngle p x) + curveRadius σ p y * sin (curveAngle p y)) * hY -
      curveRadius σ p x ^ 2 * sin_sq_add_cos_sq (curveAngle p x) +
      curveRadius σ p y ^ 2 * sin_sq_add_cos_sq (curveAngle p y)
  rw [hR] at hX hY
  have hexp : Circle.exp (curveAngle p x) = Circle.exp (curveAngle p y) := by
    refine Subtype.ext ?_
    rw [Circle.coe_exp, Circle.coe_exp]
    apply Complex.ext
    · simp [Complex.exp_ofReal_mul_I_re, mul_left_cancel₀ hRy.ne' hX]
    · simp [Complex.exp_ofReal_mul_I_im, mul_left_cancel₀ hRy.ne' hY]
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hexp
  -- strictly inside a band the radius is strictly between the two outer radii
  have hends : ∀ x y : ℝ, |segOffset x| < 1 / 2 → 1 / 2 ≤ |segOffset y| →
      curveRadius σ p x ≠ curveRadius σ p y := fun x y hx hy => by
    rw [radius_eq_radiusAlong, radius_eq_radiusAlong]
    have ha : |curveParam y| = 1 := by
      rw [curveParam, segParam, abs_mul, abs_strandParam_of_ge hy, mul_one]
      rcases segDir_eq (segIndex y) with e | e <;> simp [e]
    rw [radiusAlong_of_abs_eq_one ha, ← radiusAlong_of_abs_eq_one ha (p (segBand (segIndex x)))]
    intro e
    have := (strictMonoOn_radiusAlong hσ₁ hinc _).injOn (abs_le.1 (abs_curveParam_le x))
      (abs_le.1 ha.le) e
    have h' := abs_segParam_lt (n := segIndex x) hx
    rw [← curveParam, this, ha] at h'
    exact lt_irrefl _ h'
  rcases lt_or_ge |segOffset x| (1 / 2) with hx | hx <;>
    rcases lt_or_ge |segOffset y| (1 / 2) with hy | hy
  · -- both inside bands
    have hbx : |(segCoord p (segIndex x) (segOffset x)).re| ≤ 1 / 2 :=
      (Complex.abs_re_le_norm _).trans (norm_strandCoord_le _ _ (neg_segDir_eq _))
    have hby : |(segCoord p (segIndex y) (segOffset y)).re| ≤ 1 / 2 :=
      (Complex.abs_re_le_norm _).trans (norm_strandCoord_le _ _ (neg_segDir_eq _))
    rw [curveAngle, curveAngle, segAngle_of_lt hx, segAngle_of_lt hy] at hk
    obtain ⟨d, hd⟩ : ∃ d : ℤ, d = segIndex y - segIndex x - 3 * k := ⟨_, rfl⟩
    have hd' : (d : ℝ) * (2 * π / 3) = (segCoord p (segIndex y) (segOffset y)).re -
        (segCoord p (segIndex x) (segOffset x)).re := by
      rw [hd]
      push_cast
      linear_combination hk
    have hd0 : d = 0 := by
      rw [abs_le] at hbx hby
      by_contra hne
      rcases lt_or_gt_of_ne hne with h' | h'
      · have : (d : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h'
        nlinarith
      · have : (1 : ℝ) ≤ d := by exact_mod_cast h'
        nlinarith
    rw [hd0, Int.cast_zero, zero_mul] at hd'
    have hband : segBand (segIndex y) = segBand (segIndex x) := by
      refine Fin.ext ?_
      show ((-segIndex y) % 3).toNat = ((-segIndex x) % 3).toNat
      omega
    have hα : curveParam x = curveParam y := by
      rw [radius_eq_radiusAlong, radius_eq_radiusAlong, hband] at hR
      exact (strictMonoOn_radiusAlong hσ₁ hinc _).injOn (abs_le.1 (abs_curveParam_le x))
        (abs_le.1 (abs_curveParam_le y)) hR
    obtain ⟨j, hj⟩ : ∃ j : ℤ, segIndex y = segIndex x + 6 * j ∨
        segIndex y = segIndex x + 3 + 6 * j := ⟨k / 2, by omega⟩
    rcases hj with hj | hj
    · refine Or.inl ⟨j, ?_⟩
      have hdir : segDir (segIndex y) = segDir (segIndex x) := by
        have : Even (segIndex y) ↔ Even (segIndex x) := by
          rw [Int.even_iff, Int.even_iff]; omega
        simp only [segDir, this]
      have hu : segOffset y = segOffset x := by
        simp only [curveParam, segParam, hdir] at hα
        refine strictMonoOn_strandParam.injOn (abs_le.1 hy.le) (abs_le.1 hx.le)
          (mul_left_cancel₀ ?_ hα.symm)
        rcases segDir_eq (segIndex x) with e | e <;> simp [e]
      rw [eq_add_segOffset y, hu, hj]
      conv_rhs => rw [eq_add_segOffset x]
      push_cast
      ring
    · refine Or.inr ?_
      have hdir : segDir (segIndex y) = -segDir (segIndex x) := by
        have : Even (segIndex y) ↔ ¬ Even (segIndex x) := by
          rw [Int.even_iff, Int.even_iff]; omega
        simp only [segDir, this]
        split_ifs <;> simp_all
      have hu : segOffset y = -segOffset x := by
        simp only [curveParam, segParam, hdir] at hα
        refine strictMonoOn_strandParam.injOn (abs_le.1 hy.le)
          (abs_le.1 ((abs_neg _).trans_le hx.le))
          (mul_left_cancel₀ ?_ (hα.symm.trans ?_))
        · rcases segDir_eq (segIndex x) with e | e <;> simp [e]
        · rw [strandParam_neg, neg_mul_neg]
      have hre : (segCoord p (segIndex y) (segOffset y)).re =
          -(segCoord p (segIndex x) (segOffset x)).re := by
        simp only [segCoord, strandCoord_re, hband, hdir]
        rw [show segParam (segIndex y) (segOffset y) = segParam (segIndex x) (segOffset x) from
          hα.symm]
        ring
      refine ⟨hx, hu, ⟨j, hj⟩, ?_, ?_⟩
      · have h0 : (segCoord p (segIndex x) (segOffset x)).re = 0 := by linarith
        rw [segCoord, strandCoord_re] at h0
        have hne : -segDir (segIndex x) * strandRadius (curveParam x) ≠ 0 :=
          mul_ne_zero (by rcases segDir_eq (segIndex x) with e | e <;> simp [e])
            ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_strandRadius _)).ne'
        exact (mul_eq_zero.1 ((div_eq_zero_iff.1 h0).resolve_right two_ne_zero)).resolve_left hne
      · have hs : curveShift σ p y = -curveShift σ p x := by
          simp only [curveShift, segCoord, strandCoord_im, hband, hdir]
          rw [show segParam (segIndex y) (segOffset y) = segParam (segIndex x) (segOffset x) from
            hα.symm]
          ring
        rw [curveHeight, curveHeight, hs, ← hα, stereoHeight, stereoHeight, neg_sq, neg_mul,
          neg_div]
  · exact absurd hR (hends x y hx hy)
  · exact absurd hR.symm (hends y x hy hx)
  · refine Or.inl ?_
    rw [curveAngle, curveAngle, segAngle_of_ge hp (by linarith), segAngle_of_ge hp (by linarith),
      ← eq_add_segOffset, ← eq_add_segOffset] at hk
    obtain ⟨j, rfl | rfl⟩ : ∃ j : ℤ, k = 2 * j ∨ k = 2 * j + 1 := ⟨k / 2, by omega⟩
    · exact ⟨j, by push_cast at hk; linear_combination hk⟩
    · exfalso
      push_cast at hk
      have hidx : segIndex y = segIndex x + 6 * j + 3 := by
        refine segIndex_eq ?_ ?_ <;> push_cast <;>
          linarith [(segOffset_mem x).1, (segOffset_mem x).2, eq_add_segOffset x]
      have hu : segOffset y = segOffset x := by
        rw [segOffset, segOffset, hidx]
        push_cast
        linear_combination hk
      have hdir : segDir (segIndex y) = -segDir (segIndex x) := by
        have : Even (segIndex y) ↔ ¬ Even (segIndex x) := by
          rw [Int.even_iff, Int.even_iff]; omega
        simp only [segDir, this]
        split_ifs <;> simp_all
      have ha : ∀ z, 1 / 2 ≤ |segOffset z| →
          curveRadius σ p z = stereoRadius 0 (curveParam z) := fun z hz => by
        rw [radius_eq_radiusAlong, radiusAlong_of_abs_eq_one]
        rw [curveParam, segParam, abs_mul, abs_strandParam_of_ge hz, mul_one]
        rcases segDir_eq (segIndex z) with e | e <;> simp [e]
      have hflip : curveParam y = -curveParam x := by
        rw [curveParam, curveParam, segParam, segParam, hdir, hu, neg_mul]
      rw [ha x hx, ha y hy, hflip] at hR
      have h0 : radiusAlong σ (p 0) (curveParam x) = radiusAlong σ (p 0) (-curveParam x) := by
        have h1 : |curveParam x| = 1 := by
          rw [curveParam, segParam, abs_mul, abs_strandParam_of_ge hx, mul_one]
          rcases segDir_eq (segIndex x) with e | e <;> simp [e]
        rw [radiusAlong_of_abs_eq_one h1, radiusAlong_of_abs_eq_one (by rwa [abs_neg]), hR]
      have hmem := abs_le.1 (abs_curveParam_le x)
      have := (strictMonoOn_radiusAlong hσ₁ hinc 0).injOn hmem
        ⟨by linarith [hmem.2], by linarith [hmem.1]⟩ h0
      rw [curveParam, segParam_of_half_le hx] at this
      split_ifs at this <;> rcases segDir_eq (segIndex x) with e | e <;> rw [e] at this <;>
        norm_num at this

/-- The curve is embedded. -/
theorem curve_injective (hσ₀ : σ ≠ 0) {x y : ℝ} (hX : curveX σ p x = curveX σ p y)
    (hY : curveY σ p x = curveY σ p y) (hZ : curveHeight σ p x = curveHeight σ p y) :
    ∃ k : ℤ, y = x + k * (4 * π) := by
  rcases curve_double_point hp hσ₁ hinc hX hY with h | ⟨hu, -, -, hc, hh⟩
  · exact h
  · exfalso
    have h0 : curveHeight σ p x = 0 := by linarith
    rw [curveHeight, stereoHeight, div_eq_zero_iff] at h0
    have hα : curveParam x ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 (abs_segParam_lt hu)
    have h1 := (mul_eq_zero.1 (h0.resolve_right
      (stereoDenom_pos (sq_curveShift_lt hσ₁ x) (abs_curveParam_le x)).ne')).resolve_right
      (sqrt_pos.2 (by linarith)).ne'
    rw [curveShift, segCoord, strandCoord_im, halfHeight] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact hσ₀ h2
    · have hs : sin (p (segBand (segIndex x)) * π * twistShare (curveParam x)) = 0 := by
        rcases mul_eq_zero.1 h2 with h3 | h3
        · rcases segDir_eq (segIndex x) with e | e <;> rw [e] at h3 <;> norm_num at h3
        · exact (mul_eq_zero.1 ((div_eq_zero_iff.1 h3).resolve_right two_ne_zero)).resolve_left
            ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (half_le_strandRadius _)).ne'
      nlinarith [sin_sq_add_cos_sq (p (segBand (segIndex x)) * π * twistShare (curveParam x))]

end Knot.PretzelCover
