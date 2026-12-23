import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Tubing a flat disc into a round sphere

In `ℂ × ℂ`, the flat disc of radius two in `ℂ × 0` and the disc of radius three in `0 × ℂ` meet in
the origin, and the round sphere of radius one around `(0, 3)` in `ℂ × ℝ` meets the second disc in
`(0, 2)`.  The crossing in the origin is removed by a tube along the segment between the two points.
-/

open Metric Set

namespace Published3.TubingExample

/-- The closed unit disc. -/
abbrev Disc := closedBall (0 : ℂ) 1

/-- The unit sphere. -/
abbrev Sphere := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The flat disc of radius two. -/
noncomputable def plane : C(Disc, ℂ × ℂ) := ⟨fun w => (2 * w, 0), by fun_prop⟩

/-- The disc of radius three that meets the flat disc in the origin. -/
noncomputable def axis : C(Disc, ℂ × ℂ) := ⟨fun w => (0, 3 * w), by fun_prop⟩

/-- The round sphere around the point `(0, 3)`. -/
noncomputable def roundSphere : C(Sphere, ℂ × ℂ) :=
  ⟨fun x => (x.1 0 + x.1 1 * Complex.I, (3 + x.1 2 : ℝ)), by fun_prop⟩

/-- The flat disc, tubed into the round sphere. -/
noncomputable def tubed : C(Disc, ℂ × ℂ) :=
  ⟨fun w => (w / (max (1 / 4) (min ‖w.1‖ (1 / 2)) : ℝ),
      (3 * max 0 (min 1 (2 - 4 * ‖w.1‖)) + √(1 - 16 * ‖w.1‖ ^ 2) : ℝ)), by
    refine .prodMk (continuous_subtype_val.div (by fun_prop) fun w => ?_) (by fun_prop)
    exact_mod_cast (lt_of_lt_of_le (by norm_num) (le_max_left (1 / 4 : ℝ) _)).ne'⟩

/-- The solid tube over the segment between the two discs. -/
noncomputable def tube (p : ℂ × ℝ) : ℂ × ℂ := (p.1, (p.2 * (3 - √(1 - ‖p.1‖ ^ 2)) : ℝ))

/-- The disc of half the radius in the flat disc. -/
noncomputable def half (z : ℂ) : Disc :=
  ⟨z / (max 2 ‖z‖ : ℝ), by
    have h : 0 < max 2 ‖z‖ := lt_of_lt_of_le two_pos (le_max_left _ _)
    rw [mem_closedBall_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg h.le,
      div_le_one h]
    exact le_max_right _ _⟩

/-- A closed hemisphere, as a disc. -/
noncomputable def hemisphere (s : ℤˣ) (z : ℂ) : Sphere :=
  ⟨if ‖z‖ ≤ 1 then !₂[z.re, z.im, (s : ℤ) * √(1 - ‖z‖ ^ 2)] else !₂[0, 0, 1], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    split_ifs with h
    · have h1 : √(1 - ‖z‖ ^ 2) ^ 2 = 1 - ‖z‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg z])
      have hs : ((s : ℤ) : ℝ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
      have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hz] at h1
      simp [Fin.sum_univ_three, mul_pow, hs, hz, h1]
    · simp [Fin.sum_univ_three]⟩

theorem coe_half {z : ℂ} (hz : ‖z‖ ≤ 2) : (half z : ℂ) = z / 2 := by simp [half, max_eq_left hz]

theorem continuous_half : Continuous half := by
  refine Continuous.subtype_mk (continuous_id.div (by fun_prop) fun z => ?_) _
  exact_mod_cast (lt_of_lt_of_le two_pos (le_max_left 2 ‖z‖)).ne'

theorem injOn_half : InjOn half (closedBall 0 1) := fun z hz w hw h => by
  rw [mem_closedBall_zero_iff] at hz hw
  have h1 := congrArg Subtype.val h
  rw [coe_half (by linarith), coe_half (by linarith)] at h1
  simpa using h1

theorem coe_hemisphere (s : ℤˣ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    (hemisphere s z : EuclideanSpace ℝ (Fin 3)) =
      !₂[z.re, z.im, (s : ℤ) * √(1 - ‖z‖ ^ 2)] := if_pos hz

theorem continuousOn_hemisphere (s : ℤˣ) : ContinuousOn (hemisphere s) (closedBall 0 1) := by
  rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
  refine ContinuousOn.congr (f := fun z : ℂ => !₂[z.re, z.im, (s : ℤ) * √(1 - ‖z‖ ^ 2)]) ?_
    fun z hz => coe_hemisphere s (mem_closedBall_zero_iff.1 hz)
  fun_prop

theorem injOn_hemisphere (s : ℤˣ) : InjOn (hemisphere s) (closedBall 0 1) := fun z hz w hw h => by
  have h1 := congrArg Subtype.val h
  rw [coe_hemisphere s (mem_closedBall_zero_iff.1 hz),
    coe_hemisphere s (mem_closedBall_zero_iff.1 hw)] at h1
  exact Complex.ext (by simpa using congrArg (· 0) h1) (by simpa using congrArg (· 1) h1)

/-- A point of the sphere lies over a point of the closed disc. -/
theorem eq_hemisphere (x : Sphere) (s : ℤˣ) (h : 0 ≤ (s : ℤ) * x.1 2) :
    ‖(x.1 0 + x.1 1 * Complex.I : ℂ)‖ ≤ 1 ∧ hemisphere s (x.1 0 + x.1 1 * Complex.I) = x := by
  have hx : x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 = 1 := by
    have h1 := mem_sphere_zero_iff_norm.1 x.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h1
    simpa [Fin.sum_univ_three] using h1
  have hn : ‖(x.1 0 + x.1 1 * Complex.I : ℂ)‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have h1 : ‖(x.1 0 + x.1 1 * Complex.I : ℂ)‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), hn]; nlinarith [sq_nonneg (x.1 2)]
  refine ⟨h1, Subtype.ext ?_⟩
  have hs : ((s : ℤ) : ℝ) ^ 2 = 1 := by rcases Int.units_eq_one_or s with rfl | rfl <;> norm_num
  have h2 : √(1 - ‖(x.1 0 + x.1 1 * Complex.I : ℂ)‖ ^ 2) = (s : ℤ) * x.1 2 := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by nlinarith [sq_nonneg (x.1 2)]) h, hn]
    linear_combination -hx - x.1 2 ^ 2 * hs
  rw [coe_hemisphere s h1, h2]
  ext i
  fin_cases i
  · simp
  · simp
  · simp only [Fin.reduceFinMk, Matrix.cons_val]
    linear_combination x.1 2 * hs

theorem injective_tube : Function.Injective tube := fun ⟨z, s⟩ ⟨w, t⟩ h => by
  obtain rfl : z = w := congrArg Prod.fst h
  have h1 : √(1 - ‖z‖ ^ 2) ≤ 1 := Real.sqrt_le_one.2 (by nlinarith [norm_nonneg z])
  have h2 : s * (3 - √(1 - ‖z‖ ^ 2)) = t * (3 - √(1 - ‖z‖ ^ 2)) :=
    Complex.ofReal_injective (congrArg Prod.snd h)
  rw [mul_right_cancel₀ (by linarith) h2]

/-- The flat disc and the round sphere are disjoint. -/
theorem plane_ne_roundSphere (x : Disc) (y : Sphere) : plane x ≠ roundSphere y := fun h => by
  have h1 : (0 : ℝ) = 3 + y.1 2 := Complex.ofReal_injective (congrArg Prod.snd h)
  have h2 := PiLp.norm_apply_le y.1 2
  rw [mem_sphere_zero_iff_norm.1 y.2, Real.norm_eq_abs] at h2
  linarith [(abs_le.1 h2).1]

/-- The tubed disc at a point whose norm is known. -/
theorem tubed_eq {w : Disc} {r m h : ℝ} (hr : ‖w.1‖ = r) (hm : max (1 / 4) (min r (1 / 2)) = m)
    (hh : 3 * max 0 (min 1 (2 - 4 * r)) + √(1 - 16 * r ^ 2) = h) :
    tubed w = (w / (m : ℂ), (h : ℂ)) := by
  subst hr hm hh
  rfl

/-- The tubed disc is flat near its boundary. -/
theorem tubed_of_le {w : Disc} (h : 1 / 2 ≤ ‖w.1‖) : tubed w = plane w := by
  have h1 : 2 - 4 * ‖w.1‖ ≤ 0 := by linarith
  rw [tubed_eq (w := w) (m := 1 / 2) (h := 0) rfl]
  · exact Prod.ext (by simp [plane, mul_comm]) (by simp [plane])
  · rw [min_eq_right h, max_eq_right (by norm_num)]
  · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith), min_eq_right (by linarith), max_eq_left h1]
    norm_num

/-- The tubed disc runs over the side of the tube. -/
theorem tubed_side {u : ℂ} (hu : ‖u‖ = 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    tubed (half ((1 - t / 2 : ℝ) * u)) = tube (u, t) := by
  have h0 : 0 < 1 - t / 2 := by linarith [ht.2]
  have h1 : ‖((1 - t / 2 : ℝ) * u : ℂ)‖ = 1 - t / 2 := by
    rw [norm_mul, hu, mul_one, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have h2 := coe_half (z := (1 - t / 2 : ℝ) * u) (by rw [h1]; linarith [ht.1])
  rw [tubed_eq (r := (1 - t / 2) / 2) (m := (1 - t / 2) / 2) (h := 3 * t), h2]
  · have h3 : ((1 - t / 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    refine Prod.ext ?_ (by simp [tube, hu, mul_comm])
    simp only [tube, Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [mul_div_right_comm, mul_div_cancel_left₀ _ (div_ne_zero h3 two_ne_zero)]
  · rw [h2, norm_div, h1]
    simp
  · rw [min_eq_left (by linarith [ht.1]), max_eq_right (by linarith [ht.2])]
  · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith [ht.2]), min_eq_right (by linarith [ht.2]),
      max_eq_right (by linarith [ht.1])]
    ring

/-- The tubed disc runs over the upper hemisphere. -/
theorem tubed_half {z : ℂ} (hz : ‖z‖ ≤ 1) :
    tubed (half (z / 2)) = roundSphere (hemisphere 1 z) := by
  have h1 : ‖z / 2‖ = ‖z‖ / 2 := by simp
  have h2 := coe_half (z := z / 2) (by rw [h1]; linarith)
  rw [tubed_eq (r := ‖z‖ / 4) (m := 1 / 4) (h := 3 + √(1 - ‖z‖ ^ 2)), h2]
  · refine Prod.ext ?_ ?_
    · simp [roundSphere, coe_hemisphere 1 hz]
      ring
    · simp [roundSphere, coe_hemisphere 1 hz]
  · rw [h2, norm_div, h1]
    norm_num
    ring
  · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
  · rw [min_eq_left (by linarith), max_eq_right one_pos.le]
    ring_nf

/-- The tubed disc does not meet the second disc. -/
theorem tubed_ne_axis (x y : Disc) : tubed x ≠ axis y := fun h => by
  have h0 : ((max (1 / 4) (min ‖x.1‖ (1 / 2)) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num) (le_max_left (1 / 4 : ℝ) _)).ne'
  have hx : x.1 = 0 := (div_eq_zero_iff.1 (congrArg Prod.fst h)).resolve_right h0
  rw [tubed_eq (r := 0) (m := 1 / 4) (h := 4) (by simp [hx]) (by norm_num) (by norm_num)] at h
  have h1 : (4 : ℝ) = ‖(3 : ℂ) * y.1‖ := by
    rw [← show ((4 : ℝ) : ℂ) = 3 * y.1 from congrArg Prod.snd h]
    norm_num
  rw [norm_mul, Complex.norm_ofNat] at h1
  linarith [mem_closedBall_zero_iff.1 y.2]

theorem tubed_of_notMem {w : Disc} (h : w ∉ half '' ball 0 1) : tubed w = plane w := by
  refine tubed_of_le (le_of_not_gt fun hw => h ?_)
  have h1 : ‖2 * w.1‖ < 1 := by rw [norm_mul, Complex.norm_ofNat]; linarith
  refine ⟨2 * w.1, mem_ball_zero_iff.2 h1, Subtype.ext ?_⟩
  rw [coe_half (by linarith), mul_div_cancel_left₀ _ two_ne_zero]

/-- The flat disc at the bottom of the tube. -/
theorem plane_half {z : ℂ} (hz : ‖z‖ ≤ 1) : plane (half z) = tube (z, 0) := by
  simp [plane, tube, coe_half (hz.trans one_le_two), mul_div_cancel₀]

theorem eq_half {z : ℂ} (hz : ‖z‖ ≤ 1) {x : Disc} (h : z = 2 * x) : half z = x := by
  refine Subtype.ext ?_
  rw [coe_half (hz.trans one_le_two), h, mul_div_cancel_left₀ _ two_ne_zero]

/-- The round sphere at the top of the tube. -/
theorem roundSphere_hemisphere {z : ℂ} (hz : ‖z‖ ≤ 1) :
    roundSphere (hemisphere (-1) z) = tube (z, 1) := by
  simp [roundSphere, tube, coe_hemisphere _ hz, sub_eq_add_neg]

theorem mem_hemisphere {x : Sphere} {z : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : tube (z, t) = roundSphere x) : x ∈ hemisphere (-1) '' closedBall 0 1 := by
  have h1 : t * (3 - √(1 - ‖z‖ ^ 2)) = 3 + x.1 2 := Complex.ofReal_injective (congrArg Prod.snd h)
  have h2 := Real.sqrt_nonneg (1 - ‖z‖ ^ 2)
  have h3 := eq_hemisphere x (-1) (by
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    nlinarith [ht.1, ht.2])
  exact ⟨_, mem_closedBall_zero_iff.2 h3.1, h3.2⟩

theorem coe_half_ofReal {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (half (4 / 3 * t : ℝ) : ℂ) = (2 / 3 * t : ℝ) := by
  rw [coe_half]
  · push_cast
    ring
  · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [ht.1])]
    linarith [ht.2]

/-- The second disc along the core of the tube. -/
theorem axis_half {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    axis (half (4 / 3 * t : ℝ)) = tube (0, t) := by
  refine Prod.ext rfl ?_
  simp only [axis, tube, ContinuousMap.coe_mk, coe_half_ofReal ht]
  norm_num
  ring

theorem eq_half_of_axis {x : Disc} {z : ℂ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h : tube (z, t) = axis x) : half (4 / 3 * t : ℝ) = x := by
  obtain rfl : z = 0 := congrArg Prod.fst h
  refine Subtype.ext (mul_left_cancel₀ (three_ne_zero (α := ℂ)) ?_)
  exact (congrArg Prod.snd (axis_half ht)).trans (congrArg Prod.snd h)

theorem image_hemisphere :
    hemisphere 1 '' closedBall 0 1 = (hemisphere (-1) '' ball 0 1)ᶜ := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    have h1 := congrArg (fun y : Sphere => y.1 2) h
    simp only [coe_hemisphere _ (mem_closedBall_zero_iff.1 hz),
      coe_hemisphere _ (mem_ball_zero_iff.1 hw).le] at h1
    have h2 : 0 < √(1 - ‖w‖ ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith [mem_ball_zero_iff.1 hw, norm_nonneg w])
    have h3 := Real.sqrt_nonneg (1 - ‖z‖ ^ 2)
    simp at h1
    linarith
  · intro hx
    rcases le_or_gt 0 (x.1 2) with h | h
    · have h1 := eq_hemisphere x 1 (by simpa using h)
      exact ⟨_, mem_closedBall_zero_iff.2 h1.1, h1.2⟩
    · have h1 := eq_hemisphere x (-1) (by simpa using h.le)
      refine absurd ⟨_, mem_ball_zero_iff.2 (h1.1.lt_of_ne fun h2 => h.ne ?_), h1.2⟩ hx
      rw [← h1.2, coe_hemisphere _ h1.1, h2]
      simp

end Published3.TubingExample
