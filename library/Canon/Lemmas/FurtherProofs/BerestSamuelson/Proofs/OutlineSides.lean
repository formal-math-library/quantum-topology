/-
The sides of an outline run along the caps.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineLink

/-!
# The sides of an outline

The two sides of an outline run along the caps, at a small distance and with constant framing in the
sheet. Nothing is moved there.

## Main results

* `Canon.PlatModel.liftBelow_straighten`: near the caps the map that moves the outlines is the
  identity.
* `Canon.PlatModel.outline_side`, `Canon.PlatModel.exists_rectangle_side`: the framed points of the
  sides.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Filter

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

variable {f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)} {y₀ : ℝ}

/-! ### The sides of an outline -/

theorem outerSign_of_le {x : ℝ} (h : 4 / 5 ≤ x) : outerSign x = 1 := by
  rw [outerSign, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem outerSign_of_abs_le {x : ℝ} (h : |x| ≤ 3 / 5) : outerSign x = 0 := by
  have h := abs_le.1 h
  rw [outerSign, smoothTransition.zero_of_nonpos (by linarith),
    smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-- Away from its ends an outline runs along its sides. -/
theorem cos_sin_of_rectangleAngle_mem {t : ℝ}
    (h : rectangleAngle (topAngle false) t ∈ Icc (1 / 16) (π + 1 / 8)) :
    |cos (2 * π * t)| ≤ 3 / 5 ∧ 4 / 5 ≤ |sin (2 * π * t)| := by
  have hc : |cos (2 * π * t)| ≤ 3 / 5 := by
    by_contra! h1
    obtain ⟨h3, h4⟩ := h
    rw [rectangleAngle, topAngle] at h3 h4
    rcases lt_abs.1 (lt_abs_roundedSign h1) with h2 | h2 <;> nlinarith [pi_gt_three, pi_le_four]
  refine ⟨hc, (sq_le_sq₀ (by norm_num) (abs_nonneg _)).1 ?_⟩
  rw [sq_abs]
  nlinarith [sin_sq_add_cos_sq (2 * π * t), sq_abs (cos (2 * π * t)), abs_nonneg (cos (2 * π * t))]

/-- Along the sides of an outline the coordinate along the axis and the framing are constant. -/
theorem rectangle_side (hy : y₀ ^ 2 = 1) {t : ℝ}
    (h : rectangleAngle (topAngle false) t ∈ Icc (1 / 16) (π + 1 / 8))
    (hs : 0 < y₀ * rectangleSide t) :
    rectangleSide t = 199 / 200 * y₀ ∧
      rectangleNormal (topAngle false) t = axialPoint (rectangleAngle (topAngle false) t) 0 y₀ := by
  obtain ⟨hc, h1⟩ := cos_sin_of_rectangleAngle_mem h
  have h2 : roundedSign (sin (2 * π * t)) = y₀ ∧ outerSign (sin (2 * π * t)) = y₀ := by
    rw [rectangleSide] at hs
    rcases sq_eq_one_iff.1 hy with rfl | rfl <;> rcases le_abs.1 h1 with h1 | h1
    · exact ⟨roundedSign_of_le h1, outerSign_of_le h1⟩
    · have := roundedSign_neg (-sin (2 * π * t))
      rw [neg_neg, roundedSign_of_le h1] at this
      linarith
    · rw [roundedSign_of_le h1] at hs
      linarith
    · rw [← neg_neg (sin (2 * π * t)), roundedSign_neg, outerSign_neg, roundedSign_of_le h1,
        outerSign_of_le h1]
      exact ⟨rfl, rfl⟩
  refine ⟨by rw [rectangleSide, h2.1], ?_⟩
  rw [rectangleNormal, outerSign_of_abs_le hc, h2.2]
  ext i
  fin_cases i <;> simp [axialPoint]

/-- The sides of an outline pass all angles. -/
theorem exists_rectangle_side (hy : y₀ ^ 2 = 1) {φ : ℝ} (hφ : φ ∈ Icc (1 / 16) (π + 1 / 8)) :
    ∃ t, rectangleAngle (topAngle false) t = φ ∧ 0 < y₀ * rectangleSide t := by
  set b := ((π + 1 / 5) - 1 / 32) / 2 with hb
  have hb0 : 0 < b := by linarith [pi_gt_three]
  obtain ⟨c, hc, hcφ⟩ := intermediate_value_Icc (by norm_num : -(4 / 5) ≤ (4 / 5 : ℝ))
    contDiff_roundedSign.continuous.continuousOn (show (φ - (1 / 32 + b)) / b ∈ _ by
      rw [roundedSign_neg, roundedSign_of_le le_rfl]
      exact ⟨by rw [le_div_iff₀ hb0]; linarith [hφ.1], by rw [div_le_one hb0]; linarith [hφ.2]⟩)
  have h1 : 2 * π * (y₀ * arccos c / (2 * π)) = y₀ * arccos c :=
    mul_div_cancel₀ _ two_pi_pos.ne'
  have h2 : cos (y₀ * arccos c) = c ∧ sin (y₀ * arccos c) = y₀ * √(1 - c ^ 2) := by
    have h3 := cos_arccos (by linarith [hc.1] : -1 ≤ c) (by linarith [hc.2])
    rcases sq_eq_one_iff.1 hy with rfl | rfl <;> simp [h3, sin_arccos]
  have h3 : rectangleAngle (topAngle false) (y₀ * arccos c / (2 * π)) = φ := by
    rw [rectangleAngle, h1, h2.1, hcφ, topAngle, mul_div_cancel₀ _ hb0.ne']
    linarith
  refine ⟨_, h3, ?_⟩
  have h4 := (cos_sin_of_rectangleAngle_mem (h3 ▸ hφ)).2
  rw [rectangleSide, h1, h2.2]
  rw [h1, h2.2] at h4
  have h5 : 4 / 5 ≤ √(1 - c ^ 2) := by
    rcases sq_eq_one_iff.1 hy with rfl | rfl <;> simpa [abs_of_nonneg (sqrt_nonneg _)] using h4
  rcases sq_eq_one_iff.1 hy with rfl | rfl
  · rw [one_mul, one_mul, roundedSign_of_le h5]
    norm_num
  · rw [neg_one_mul √(1 - c ^ 2), roundedSign_neg, roundedSign_of_le h5]
    norm_num

/-- Near the caps the outlines are not moved. -/
theorem liftBelow_straighten (hf : IsFootFixing f) (hg : IsFootFixing g) (hy : y₀ ^ 2 = 1)
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0 ^ 2 + q 2 ^ 2 - 1| < 1 / 20)
    (h1 : |q 1 - y₀| < 1 / 20) (h2 : -(1 / 4) < q 2) :
    liftBelow f g (straighten q) = straighten q := by
  by_cases h3 : q 2 < 1 / 16
  · have h4 := verticalStretch_sq (abs_le.2 ⟨h2.le, h3.le.trans (by norm_num)⟩)
    obtain ⟨h5, h6⟩ := abs_lt.1 h0
    obtain ⟨h7, h8⟩ := abs_lt.1 h1
    have h9 : (straighten q 0 ^ 2 - 1) * (1 - q 2 ^ 2) = q 0 ^ 2 + q 2 ^ 2 - 1 := by
      rw [show straighten q 0 = verticalStretch (q 2) * q 0 from rfl, mul_pow]
      linear_combination q 0 ^ 2 * h4
    have h10 : 15 / 16 < 1 - q 2 ^ 2 := by nlinarith
    have h11 : |straighten q 0 ^ 2 - 1| < 1 / 16 := by
      refine abs_lt.2 ⟨?_, ?_⟩ <;> by_contra! h <;> nlinarith
    obtain ⟨h12, h13⟩ := abs_lt.1 h11
    rcases le_total 0 (straighten q 0) with h | h
    · refine liftBelow_eq_self hf hg (e := (1, y₀)) ⟨one_pow 2, hy⟩ ?_
      change (straighten q 0 - 1) ^ 2 + (q 1 - y₀) ^ 2 ≤ 1 / 100
      nlinarith
    · refine liftBelow_eq_self hf hg (e := (-1, y₀)) ⟨by norm_num, hy⟩ ?_
      change (straighten q 0 - -1) ^ 2 + (q 1 - y₀) ^ 2 ≤ 1 / 100
      nlinarith
  · have h4 : straighten q 2 = q 2 := rfl
    rw [liftBelow, if_neg (by linarith), if_neg (by linarith)]

/-- The framed points of an outline on its sides. -/
theorem outline_side (hf : IsFootFixing f) (hg : IsFootFixing g) (hy : y₀ ^ 2 = 1) {t : ℝ}
    (h : rectangleAngle (topAngle false) t ∈ Icc (1 / 16) (π + 1 / 8))
    (hs : 0 < y₀ * rectangleSide t) :
    spaceFramedPoint (outlinePoint f g (topAngle false) t) (outlineNormal f g (topAngle false) t) =
      spaceFramedPoint
        (straighten (axialPoint (rectangleAngle (topAngle false) t) 1 (199 / 200 * y₀)))
        (fderiv ℝ straighten (axialPoint (rectangleAngle (topAngle false) t) 1 (199 / 200 * y₀))
          (axialPoint (rectangleAngle (topAngle false) t) 0 y₀)) := by
  obtain ⟨h1, h2⟩ := rectangle_side hy h hs
  rw [outlinePoint, outlineNormal, h1, h2]
  set φ := rectangleAngle (topAngle false) t
  have he : (fun q => liftBelow f g (straighten q)) =ᶠ[𝓝 (axialPoint φ 1 (199 / 200 * y₀))]
      straighten := by
    have c0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q 0 ^ 2 + q 2 ^ 2 - 1| := by fun_prop
    have c1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q 1 - y₀| := by fun_prop
    have c2 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 2 := by fun_prop
    have h3 : |(1 * cos φ) ^ 2 + (1 * sin φ) ^ 2 - 1| < 1 / 20 := by
      rw [one_mul, one_mul, cos_sq_add_sin_sq]
      norm_num
    have h4 : |199 / 200 * y₀ - y₀| < 1 / 20 := by
      rcases sq_eq_one_iff.1 hy with rfl | rfl <;> norm_num [abs_lt]
    have h5 : -(1 / 4) < 1 * sin φ := by
      linarith [neg_le_sin (φ := φ) ⟨by linarith [h.1], by linarith [h.2]⟩]
    filter_upwards [c0.continuousAt.eventually_lt continuousAt_const h3,
      c1.continuousAt.eventually_lt continuousAt_const h4,
      continuousAt_const.eventually_lt c2.continuousAt h5] with q h3 h4 h5
    exact liftBelow_straighten hf hg hy h3 h4 h5
  rw [he.eq_of_nhds, he.fderiv_eq]

end Canon.PlatModel

end
