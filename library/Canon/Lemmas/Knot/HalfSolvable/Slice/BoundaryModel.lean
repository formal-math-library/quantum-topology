/-
The disc model used to split a solid torus into a tube and a capped disc bundle.
-/
import Canon.Lemmas.Topology.SolidTorusExtension
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Splitting a solid torus along a band

A solid torus `D² × S¹` is the union of the inner part `‖u‖ ≤ ρ(v)` and of a tube around the core
of the arc of `S¹` on which `ρ < 1`.  The tube has meridian disc `{(ρ, v)}`; this file
parametrises that disc by the unit disc of `ℂ` so that the left arc `re w ≤ 1/√2` of the circle
goes identically to `ρ = 1` and the arc `exp (i · arctan s)`, `|s| ≤ 1`, to the inner edge.

## Main results

* `Knot.SliceBoundary.radial`, `Knot.SliceBoundary.angle`: the parametrisation.
* `Knot.SliceBoundary.model_injective`: it is injective.
* `Knot.SliceBoundary.radial_eq_one_iff`: the points of radius one are those of the left arc.
-/

open Metric Real SolidTorusExtension

noncomputable section

namespace Knot.SliceBoundary

/-- The parameter of the disc automorphism carrying `± i` to `exp (± i π / 4)`. -/
def shiftParam : ℝ := √2 - 1

/-- The interval `[-1, 1]`. -/
abbrev Iv : Type := Set.Icc (-1 : ℝ) 1

/-- The closed unit disc. -/
abbrev Disc : Type := closedBall (0 : ℂ) 1

theorem shiftParam_pos : 0 < shiftParam := by
  unfold shiftParam
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem shiftParam_lt_one : shiftParam < 1 := by
  unfold shiftParam
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem shiftParam_sq : shiftParam ^ 2 = 1 - 2 * shiftParam := by
  unfold shiftParam
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The automorphism of the disc fixing `± 1` with parameter `a`. -/
def shift (a : ℝ) (u : ℂ) : ℂ := (u + a) / (1 + a * u)

theorem one_add_mul_ne_zero {a : ℝ} (ha : |a| < 1) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    1 + (a : ℂ) * u ≠ 0 := fun h => by
  have h1 : ‖(a : ℂ) * u‖ = 1 := by
    rw [show (a : ℂ) * u = -1 from by linear_combination h, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg a), abs_nonneg a]

/-- The modulus under the automorphism. -/
theorem normSq_shift (a : ℝ) (u : ℂ) :
    Complex.normSq (1 + a * u) - Complex.normSq (u + a) =
      (1 - a ^ 2) * (1 - Complex.normSq u) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

theorem norm_shift_le_one {a : ℝ} (ha : |a| < 1) {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖shift a u‖ ≤ 1 := by
  have hne := one_add_mul_ne_zero ha hu
  rw [shift, norm_div, div_le_one (norm_pos_iff.2 hne)]
  have h := normSq_shift a u
  simp only [Complex.normSq_eq_norm_sq] at h
  have : 0 ≤ (1 - a ^ 2) * (1 - ‖u‖ ^ 2) := by
    apply mul_nonneg <;> nlinarith [abs_nonneg a, sq_abs a, norm_nonneg u]
  nlinarith [norm_nonneg (u + (a : ℂ)), norm_nonneg (1 + (a : ℂ) * u)]

theorem norm_shift_eq_one {a : ℝ} (ha : |a| < 1) {u : ℂ} (hu : ‖u‖ = 1) : ‖shift a u‖ = 1 := by
  have hne := one_add_mul_ne_zero ha hu.le
  rw [shift, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 hne)]
  have h := normSq_shift a u
  simp only [Complex.normSq_eq_norm_sq, hu, one_pow, sub_self, mul_zero] at h
  nlinarith [norm_nonneg (u + (a : ℂ)), norm_nonneg (1 + (a : ℂ) * u)]

theorem shift_shift_neg {a : ℝ} (ha : |a| < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    shift a (shift (-a) w) = w := by
  have h1 := one_add_mul_ne_zero (a := -a) (by rwa [abs_neg]) hw
  have h2 := one_add_mul_ne_zero ha (norm_shift_le_one (a := -a) (by rwa [abs_neg]) hw)
  have ha' : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by
    norm_cast
    nlinarith [abs_nonneg a, sq_abs a]
  unfold shift at h2 ⊢
  rw [div_eq_iff h2]
  have hx := div_mul_cancel₀ (w + ((-a : ℝ) : ℂ)) h1
  generalize (w + ((-a : ℝ) : ℂ)) / (1 + ((-a : ℝ) : ℂ) * w) = x at hx ⊢
  push_cast at hx h1
  refine mul_right_cancel₀ h1 ?_
  linear_combination (1 - w * (a : ℂ)) * hx

theorem abs_shiftParam : |shiftParam| < 1 := by
  rw [abs_of_pos shiftParam_pos]; exact shiftParam_lt_one

theorem abs_neg_shiftParam : |-shiftParam| < 1 := by
  rw [abs_neg]; exact abs_shiftParam

/-- The model coordinate of a point of the disc. -/
def coord (w : Disc) : ℂ := shift (-shiftParam) w.1

theorem norm_coord (w : Disc) : ‖coord w‖ ≤ 1 :=
  norm_shift_le_one abs_neg_shiftParam (mem_closedBall_zero_iff.1 w.2)

theorem coord_injective : Function.Injective coord := fun w w' h => by
  have := congrArg (shift shiftParam) h
  rw [coord, coord, shift_shift_neg abs_shiftParam (mem_closedBall_zero_iff.1 w.2),
    shift_shift_neg abs_shiftParam (mem_closedBall_zero_iff.1 w'.2)] at this
  exact Subtype.ext this

theorem continuous_coord : Continuous coord := by
  refine Continuous.div₀ (by fun_prop) (by fun_prop) fun w => ?_
  exact one_add_mul_ne_zero abs_neg_shiftParam (mem_closedBall_zero_iff.1 w.2)

/-- Half the length of the horizontal chord through the model coordinate. -/
def half (u : ℂ) : ℝ := √(1 - u.im ^ 2)

/-- The left end of the horizontal chord. -/
def leftEnd (u : ℂ) : ℂ := ⟨-half u, u.im⟩

theorem continuous_half : Continuous half := by
  unfold half; fun_prop

theorem sq_half {u : ℂ} (hu : ‖u‖ ≤ 1) : half u ^ 2 = 1 - u.im ^ 2 := by
  refine Real.sq_sqrt ?_
  nlinarith [abs_le.1 ((Complex.abs_im_le_norm u).trans hu)]

theorem abs_re_le_half {u : ℂ} (hu : ‖u‖ ≤ 1) : |u.re| ≤ half u := by
  refine Real.abs_le_sqrt ?_
  have := Complex.normSq_eq_norm_sq u
  rw [Complex.normSq_apply] at this
  nlinarith [norm_nonneg u]

theorem norm_leftEnd {u : ℂ} (hu : ‖u‖ ≤ 1) : ‖leftEnd u‖ = 1 := by
  have h := Complex.normSq_eq_norm_sq (leftEnd u)
  rw [Complex.normSq_apply] at h
  have h2 := sq_half hu
  simp only [leftEnd] at h ⊢
  nlinarith [norm_nonneg (⟨-half u, u.im⟩ : ℂ)]

theorem continuous_leftEnd : Continuous leftEnd := by
  have : leftEnd = fun u => (-(half u : ℂ)) + (u.im : ℂ) * Complex.I := by
    funext u; apply Complex.ext <;> simp [leftEnd]
  rw [this]
  have := continuous_half
  fun_prop

/-- The radius of the point of the solid torus. -/
def radial (w : Disc) : ℝ := 1 - half (coord w) * ((coord w).re + half (coord w)) / 4

theorem continuous_radial : Continuous radial := by
  have := continuous_half
  have := continuous_coord
  unfold radial
  fun_prop

theorem radial_mem (w : Disc) : 1 / 2 ≤ radial w ∧ radial w ≤ 1 := by
  have h := abs_le.1 (abs_re_le_half (norm_coord w))
  have h0 : 0 ≤ half (coord w) := Real.sqrt_nonneg _
  have h1 : half (coord w) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith)
  have h2 : half (coord w) * ((coord w).re + half (coord w)) ≤
      half (coord w) * (2 * half (coord w)) := mul_le_mul_of_nonneg_left (by linarith) h0
  constructor
  · unfold radial; nlinarith
  · unfold radial; nlinarith

/-- The angle of the point of the solid torus. -/
def angle (w : Disc) : Circle :=
  ⟨shift shiftParam (leftEnd (coord w)), mem_sphere_zero_iff_norm.2
    (norm_shift_eq_one abs_shiftParam (norm_leftEnd (norm_coord w)))⟩

theorem continuous_angle : Continuous angle := by
  have := continuous_leftEnd.comp continuous_coord
  refine Continuous.subtype_mk ?_ _
  refine Continuous.div₀ (by fun_prop) (by fun_prop) fun w => ?_
  exact one_add_mul_ne_zero abs_shiftParam (norm_leftEnd (norm_coord w)).le

/-- **The parametrisation of the meridian disc is injective.** -/
theorem model_injective {w w' : Disc} (hr : radial w = radial w') (ha : angle w = angle w') :
    w = w' := by
  refine coord_injective ?_
  have hL : leftEnd (coord w) = leftEnd (coord w') := by
    have := congrArg (shift (-shiftParam)) (congrArg Subtype.val ha)
    simp only [angle] at this
    have e : ∀ u : ℂ, ‖u‖ ≤ 1 → shift (-shiftParam) (shift shiftParam u) = u := fun u hu => by
      simpa using shift_shift_neg (a := -shiftParam) abs_neg_shiftParam hu
    rwa [e _ (norm_leftEnd (norm_coord w)).le, e _ (norm_leftEnd (norm_coord w')).le] at this
  have him : (coord w).im = (coord w').im := by simpa [leftEnd] using congrArg Complex.im hL
  have hh : half (coord w) = half (coord w') := by rw [half, half, him]
  refine Complex.ext ?_ him
  have h := abs_le.1 (abs_re_le_half (norm_coord w))
  have h' := abs_le.1 (abs_re_le_half (norm_coord w'))
  simp only [radial, ← hh] at hr
  rw [← hh] at h'
  rcases eq_or_ne (half (coord w)) 0 with h0 | h0
  · rw [h0] at h h'; linarith
  · have := mul_left_cancel₀ h0 (show half (coord w) * ((coord w).re + half (coord w)) =
      half (coord w) * ((coord w').re + half (coord w)) by linarith)
    linarith

theorem exists_re_coord_eq {w : Disc} (hw : ‖w.1‖ = 1) :
    ∃ k : ℝ, 0 < k ∧ (coord w).re = k * (w.1.re - 1 / √2) := by
  have hne := one_add_mul_ne_zero abs_neg_shiftParam (mem_closedBall_zero_iff.1 w.2)
  have hpos := Complex.normSq_pos.2 hne
  have h1 : w.1.re * w.1.re + w.1.im * w.1.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw, one_pow]
  have hc : 1 / √2 * (1 + shiftParam ^ 2) = 2 * shiftParam := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    field_simp
    unfold shiftParam
    nlinarith
  refine ⟨(1 + shiftParam ^ 2) / Complex.normSq (1 + ((-shiftParam : ℝ) : ℂ) * w.1),
    by positivity, ?_⟩
  rw [coord, shift, Complex.div_re, ← add_div, div_mul_eq_mul_div]
  congr 1
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  linear_combination (-shiftParam) * h1 + hc

theorem re_coord_nonpos_iff {w : Disc} (hw : ‖w.1‖ = 1) :
    (coord w).re ≤ 0 ↔ w.1.re ≤ 1 / √2 := by
  obtain ⟨k, hk, h⟩ := exists_re_coord_eq hw
  rw [h, mul_nonpos_iff]
  constructor
  · rintro (⟨-, h'⟩ | ⟨h', -⟩) <;> linarith
  · exact fun h' => .inl ⟨hk.le, by linarith⟩

/-- **Radius one is the left arc.** -/
theorem radial_eq_one_iff (w : Disc) : radial w = 1 ↔ ‖w.1‖ = 1 ∧ w.1.re ≤ 1 / √2 := by
  have hu := norm_coord w
  have hsq := sq_half hu
  have hh := abs_le.1 (abs_re_le_half hu)
  have hn := Complex.normSq_eq_norm_sq (coord w)
  rw [Complex.normSq_apply] at hn
  have hback : shift shiftParam (coord w) = w.1 :=
    shift_shift_neg abs_shiftParam (mem_closedBall_zero_iff.1 w.2)
  constructor
  · intro h
    have hx : (coord w).re = -half (coord w) := by
      have : half (coord w) * ((coord w).re + half (coord w)) = 0 := by
        simp only [radial] at h; linarith
      rcases mul_eq_zero.1 this with h0 | h0
      · rw [h0] at hh ⊢; linarith
      · linarith
    have hu1 : ‖coord w‖ = 1 := by
      rw [hx] at hn
      nlinarith [norm_nonneg (coord w)]
    have hw : ‖w.1‖ = 1 := by rw [← hback]; exact norm_shift_eq_one abs_shiftParam hu1
    exact ⟨hw, (re_coord_nonpos_iff hw).1 (by rw [hx]; linarith)⟩
  · rintro ⟨hw, hre⟩
    have hx := (re_coord_nonpos_iff hw).2 hre
    have hu1 : ‖coord w‖ = 1 := norm_shift_eq_one abs_neg_shiftParam hw
    rw [hu1] at hn
    have : (coord w).re + half (coord w) = 0 := by nlinarith
    rw [radial, this]; ring

/-- On the left arc the angle is the point itself. -/
theorem angle_eq_of_radial_eq_one {w : Disc} (h : radial w = 1) : (angle w : ℂ) = w.1 := by
  obtain ⟨hw, hre⟩ := (radial_eq_one_iff w).1 h
  have hx := (re_coord_nonpos_iff hw).2 hre
  have hu1 : ‖coord w‖ = 1 := norm_shift_eq_one abs_neg_shiftParam hw
  have hn := Complex.normSq_eq_norm_sq (coord w)
  rw [Complex.normSq_apply, hu1] at hn
  have hsq := sq_half (norm_coord w)
  have h0 : 0 ≤ half (coord w) := Real.sqrt_nonneg _
  have : leftEnd (coord w) = coord w := by
    refine Complex.ext ?_ rfl
    have : (coord w).re ^ 2 = half (coord w) ^ 2 := by nlinarith
    simp only [leftEnd]
    nlinarith
  change shift shiftParam (leftEnd (coord w)) = w.1
  rw [this]
  exact shift_shift_neg abs_shiftParam (mem_closedBall_zero_iff.1 w.2)

/-- The point `exp (i · arctan s)` of the circle. -/
def arcPoint (s : ℝ) : Circle := Circle.exp (arctan s)

theorem continuous_arcPoint : Continuous arcPoint :=
  Circle.exp.continuous.comp continuous_arctan

theorem re_arcPoint (s : ℝ) : (arcPoint s : ℂ).re = 1 / √(1 + s ^ 2) := by
  rw [arcPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_arctan]

theorem im_arcPoint (s : ℝ) : (arcPoint s : ℂ).im = s / √(1 + s ^ 2) := by
  rw [arcPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arctan]

theorem arcPoint_injective : Function.Injective arcPoint := fun s t h => by
  have hre := congrArg (fun z : Circle => (z : ℂ).re) h
  have him := congrArg (fun z : Circle => (z : ℂ).im) h
  simp only [re_arcPoint, im_arcPoint] at hre him
  have hs : √(1 + s ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have ht : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  rw [div_eq_div_iff hs ht, one_mul, one_mul] at hre
  rw [← hre, div_left_inj' ht] at him
  exact him

/-- The arc `arcPoint [-1, 1]` is the part `re ≥ 1/√2` of the circle. -/
theorem exists_arcPoint {z : Circle} (h : 1 / √2 ≤ (z : ℂ).re) :
    ∃ s : Iv, arcPoint s = z := by
  have h2 : 0 < √2 := by positivity
  have hre : 0 < (z : ℂ).re := lt_of_lt_of_le (by positivity) h
  have hn : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Circle.normSq_coe]
  have hsqrt : √(1 + ((z : ℂ).im / (z : ℂ).re) ^ 2) = 1 / (z : ℂ).re := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2 ?_
    field_simp
    linarith
  have hc : 1 ≤ 2 * ((z : ℂ).re * (z : ℂ).re) := by
    have := mul_le_mul h h (by positivity) hre.le
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)] at this
    linarith
  refine ⟨⟨(z : ℂ).im / (z : ℂ).re, ?_⟩, Circle.ext (Complex.ext ?_ ?_)⟩
  · rw [Set.mem_Icc, ← abs_le, abs_div, div_le_one (abs_pos.2 hre.ne'), abs_of_pos hre]
    exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
  · rw [re_arcPoint, hsqrt, one_div_one_div]
  · rw [im_arcPoint, hsqrt]
    field_simp

theorem re_arcPoint_ge (s : Iv) : 1 / √2 ≤ (arcPoint s : ℂ).re := by
  rw [re_arcPoint]
  refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt ?_)
  nlinarith [s.2.1, s.2.2]

theorem re_arcPoint_eq_iff (s : Iv) :
    (arcPoint s : ℂ).re ≤ 1 / √2 ↔ ((s : ℝ) = -1 ∨ (s : ℝ) = 1) := by
  rw [re_arcPoint, one_div_le_one_div (Real.sqrt_pos.2 (by positivity)) (by positivity),
    Real.sqrt_le_sqrt_iff (by positivity)]
  constructor
  · intro h
    rcases le_or_gt (s : ℝ) 0 with h0 | h0
    · left; nlinarith [s.2.1]
    · right; nlinarith [s.2.2]
  · rintro (h | h) <;> rw [h] <;> norm_num

/-- The radius along the inner edge. -/
def edgeRadial (s : Iv) : ℝ := radial (circleToDisc (arcPoint s))

/-- The angle along the inner edge. -/
def edgeAngle (s : Iv) : Circle := angle (circleToDisc (arcPoint s))

theorem continuous_edge : Continuous edgeRadial ∧ Continuous edgeAngle := by
  have h : Continuous fun s : Iv => circleToDisc (arcPoint s) := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtype_val.comp (continuous_arcPoint.comp continuous_subtype_val)
  exact ⟨continuous_radial.comp h, continuous_angle.comp h⟩

theorem edgeRadial_eq_one_iff (s : Iv) : edgeRadial s = 1 ↔ ((s : ℝ) = -1 ∨ (s : ℝ) = 1) := by
  rw [edgeRadial, radial_eq_one_iff, ← re_arcPoint_eq_iff]
  exact and_iff_right (Circle.norm_coe _)

theorem edgeAngle_of_end {s : Iv} (h : (s : ℝ) = -1 ∨ (s : ℝ) = 1) :
    edgeAngle s = arcPoint s :=
  Circle.ext (angle_eq_of_radial_eq_one ((edgeRadial_eq_one_iff s).2 h))

/-- Every point of the circle is on the left arc or is `arcPoint s` for some `s`. -/
theorem radial_ofCircle_cases (z : Circle) :
    radial (circleToDisc z) = 1 ∨ ∃ s : Iv, arcPoint s = z := by
  rcases le_or_gt (z : ℂ).re (1 / √2) with h | h
  · exact .inl ((radial_eq_one_iff _).2 ⟨Circle.norm_coe z, h⟩)
  · exact .inr (exists_arcPoint h.le)

/-- The inner edge keeps on one side: below it the radius is smaller, so a point `(r, v)` with
`r` below the edge at `v` is not in the meridian disc. -/
theorem edgeRadial_le_radial {w : Disc} {s : Iv} (h : angle w = edgeAngle s) :
    edgeRadial s ≤ radial w := by
  have hw := norm_coord w
  have hs := norm_coord (circleToDisc (arcPoint s))
  have hL : leftEnd (coord w) = leftEnd (coord (circleToDisc (arcPoint s))) := by
    have := congrArg (shift (-shiftParam)) (congrArg Subtype.val h)
    simp only [edgeAngle, angle] at this
    have e : ∀ u : ℂ, ‖u‖ ≤ 1 → shift (-shiftParam) (shift shiftParam u) = u := fun u hu => by
      simpa using shift_shift_neg (a := -shiftParam) abs_neg_shiftParam hu
    rwa [e _ (norm_leftEnd hw).le, e _ (norm_leftEnd hs).le] at this
  have him : (coord w).im = (coord (circleToDisc (arcPoint s))).im := by simpa [leftEnd] using congrArg Complex.im hL
  have hh : half (coord w) = half (coord (circleToDisc (arcPoint s))) := by rw [half, half, him]
  set v := circleToDisc (arcPoint s) with hv
  have hv1 : ‖v.1‖ = 1 := Circle.norm_coe _
  have hu1 : ‖coord v‖ = 1 := norm_shift_eq_one abs_neg_shiftParam hv1
  have hn := Complex.normSq_eq_norm_sq (coord v)
  rw [Complex.normSq_apply, hu1] at hn
  have hsq := sq_half hs
  have h0 : 0 ≤ half (coord v) := Real.sqrt_nonneg _
  have hx : (coord v).re = half (coord v) := by
    obtain ⟨k, hk, hre⟩ := exists_re_coord_eq hv1
    have : 0 ≤ (coord v).re := by
      rw [hre]
      exact mul_nonneg hk.le (sub_nonneg.2 (re_arcPoint_ge s))
    nlinarith
  have hb := abs_le.1 (abs_re_le_half hw)
  change radial v ≤ radial w
  simp only [radial, hh, hx]
  rw [hh] at hb
  nlinarith [mul_le_mul_of_nonneg_left hb.2 h0]

/-- The angle stays on the left arc. -/
theorem re_angle_le (w : Disc) : (angle w : ℂ).re ≤ 1 / √2 := by
  refine (re_coord_nonpos_iff (w := circleToDisc (angle w)) (Circle.norm_coe _)).1 ?_
  have h : coord (circleToDisc (angle w)) = leftEnd (coord w) := by
    change shift (-shiftParam) (shift shiftParam (leftEnd (coord w))) = _
    simpa using shift_shift_neg (a := -shiftParam) abs_neg_shiftParam
      (norm_leftEnd (norm_coord w)).le
  rw [h]
  exact neg_nonpos.2 (Real.sqrt_nonneg _)

/-- The angle along the inner edge determines the parameter. -/
theorem edgeAngle_injective : Function.Injective edgeAngle := fun s t h => by
  have h1 : edgeRadial s ≤ edgeRadial t := edgeRadial_le_radial h.symm
  have h2 : edgeRadial t ≤ edgeRadial s := edgeRadial_le_radial h
  exact Subtype.ext (arcPoint_injective (Circle.ext
    (congrArg (fun w : Disc => w.1) (model_injective (le_antisymm h1 h2) h))))

/-- **The parametrisation is onto the meridian disc**: over each point `v` of the left arc there
is one point of the inner edge, and all radii from there to one are attained. -/
theorem exists_model {v : Circle} (hv : (v : ℂ).re ≤ 1 / √2) :
    ∃ s : Iv, edgeAngle s = v ∧
      ∀ ρ : ℝ, edgeRadial s ≤ ρ → ρ ≤ 1 → ∃ w, radial w = ρ ∧ angle w = v := by
  set e := coord (circleToDisc v) with he
  have hev : shift shiftParam e = (v : ℂ) :=
    shift_shift_neg abs_shiftParam (Circle.norm_coe v).le
  have he1 : ‖e‖ = 1 := norm_shift_eq_one abs_neg_shiftParam (Circle.norm_coe v)
  have hre : e.re ≤ 0 := (re_coord_nonpos_iff (w := circleToDisc v) (Circle.norm_coe v)).2 hv
  have hn := Complex.normSq_eq_norm_sq e
  rw [Complex.normSq_apply, he1] at hn
  have hh : half e = -e.re := by
    rw [half, show 1 - e.im ^ 2 = (-e.re) ^ 2 by nlinarith, Real.sqrt_sq (by linarith)]
  set h := half e with hhdef
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have key : ∀ x : ℝ, |x| ≤ h → ∃ w : Disc, coord w = (⟨x, e.im⟩ : ℂ) ∧
      radial w = 1 - h * (x + h) / 4 ∧ angle w = v := by
    intro x hx
    have hu : ‖(⟨x, e.im⟩ : ℂ)‖ ≤ 1 := by
      have := Complex.normSq_eq_norm_sq (⟨x, e.im⟩ : ℂ)
      rw [Complex.normSq_apply] at this
      have hxx := sq_le_sq.2 (hx.trans_eq (abs_of_nonneg h0).symm)
      rw [hh] at hxx
      simp only at this
      nlinarith [norm_nonneg (⟨x, e.im⟩ : ℂ)]
    refine ⟨⟨shift shiftParam ⟨x, e.im⟩,
      mem_closedBall_zero_iff.2 (norm_shift_le_one abs_shiftParam hu)⟩, ?_⟩
    have hc : coord ⟨shift shiftParam ⟨x, e.im⟩,
        mem_closedBall_zero_iff.2 (norm_shift_le_one abs_shiftParam hu)⟩ = ⟨x, e.im⟩ := by
      simpa [coord] using shift_shift_neg (a := -shiftParam) abs_neg_shiftParam hu
    refine ⟨hc, ?_, Circle.ext ?_⟩
    · simp only [radial, hc, half, hhdef]
    · change shift shiftParam (leftEnd (coord _)) = (v : ℂ)
      rw [hc, ← hev]
      congr 1
      refine Complex.ext ?_ rfl
      change -h = e.re
      linarith
  obtain ⟨w₀, hc₀, -, ha₀⟩ := key h (le_of_eq (abs_of_nonneg h0))
  have hw₀ : ‖w₀.1‖ = 1 := by
    have := shift_shift_neg abs_shiftParam (mem_closedBall_zero_iff.1 w₀.2)
    rw [← this]
    refine norm_shift_eq_one abs_shiftParam ?_
    change ‖coord w₀‖ = 1
    rw [hc₀]
    have := Complex.normSq_eq_norm_sq (⟨h, e.im⟩ : ℂ)
    rw [Complex.normSq_apply] at this
    simp only at this
    rw [hh] at this ⊢
    nlinarith [norm_nonneg (⟨-e.re, e.im⟩ : ℂ)]
  obtain ⟨s, hs⟩ : ∃ s : Iv, arcPoint s = ⟨w₀.1, mem_sphere_zero_iff_norm.2 hw₀⟩ := by
    refine exists_arcPoint ?_
    obtain ⟨k, hk, hr⟩ := exists_re_coord_eq hw₀
    rw [hc₀] at hr
    simp only at hr
    change 1 / √2 ≤ w₀.1.re
    nlinarith
  have hs' : circleToDisc (arcPoint s) = w₀ := by rw [hs]; rfl
  refine ⟨s, by rw [edgeAngle, hs', ha₀], fun ρ hρ hρ1 => ?_⟩
  have hb : edgeRadial s = 1 - h * (h + h) / 4 := by
    rw [edgeRadial, hs', radial, hc₀]
    simp only [half, hhdef]
  rw [hb] at hρ
  rcases h0.eq_or_lt with h00 | hpos
  · obtain ⟨w, -, hr, ha⟩ := key 0 (by simp [h0])
    refine ⟨w, ?_, ha⟩
    rw [hr, ← h00]
    rw [← h00] at hρ
    linarith
  · obtain ⟨w, -, hr, ha⟩ := key (4 * (1 - ρ) / h - h) (by
      rw [abs_le]
      have h1 : 0 ≤ 4 * (1 - ρ) / h := div_nonneg (by linarith) h0
      have h2 : 4 * (1 - ρ) / h ≤ 2 * h := by rw [div_le_iff₀ hpos]; linarith
      exact ⟨by linarith, by linarith⟩)
    refine ⟨w, ?_, ha⟩
    rw [hr]
    field_simp
    ring

end Knot.SliceBoundary
