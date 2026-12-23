/-
A finger of a line of the plane which crosses a parallel line twice at right angles.
-/
import Canon.Lemmas.Analysis.CompactFamilyIsotopy
import Canon.Lemmas.Analysis.NormalInterpolation
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Analysis.SmoothTransitionSlope

/-!
# A finger of a line

In `ℝ³` an isotopy with compact support moves the line `y = 1`, `z = 0` to the curve
`x ↦ (fingerX x, fingerY x, 0)`, which meets the line `y = 0`, `z = 0` at the two points with
`x = ± 3/2` only, and there at right angles.  The isotopy keeps the third coordinate, and near the
plane `z = 0` it does not depend on it.

## Main results

* `FurtherProofs.KuperbergExponent.exists_finger`: the isotopy.
* `FurtherProofs.KuperbergExponent.hasDerivAt_fingerX`, `fingerX_slope_nonneg`: the curve never
  runs back.
-/

open Set CompactFamily Real
open scoped ContDiff

noncomputable section

namespace FurtherProofs.KuperbergExponent

/-- A function with compact support whose slope in one coordinate direction is above `-1` gives
an isotopy which moves the points in this direction. -/
theorem exists_isIsotopy_shear (i : Fin 3) {A : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hA : ContDiff ℝ ∞ A) {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    (h0 : ∀ v, v ∉ C → A v = 0) (hd : ∀ v, -1 < fderiv ℝ A v (EuclideanSpace.single i 1)) :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsIsotopy C φ ∧
      ∀ v, φ 1 v = v + A v • EuclideanSpace.single i 1 := by
  set Φ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s v =>
    v + (s * A v) • EuclideanSpace.single i 1 with hΦ
  have hsm : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => Φ q.1 q.2 :=
    contDiff_snd.add ((contDiff_fst.mul (hA.comp contDiff_snd)).smul contDiff_const)
  have hdet : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, 0 < (fderiv ℝ (Φ s) p).det := by
    intro s hs p
    have h1 : HasFDerivAt (Φ s) (ContinuousLinearMap.id ℝ _ +
        (s • fderiv ℝ A p).smulRight (EuclideanSpace.single i 1)) p :=
      (hasFDerivAt_id p).add
        ((((hA.differentiable (by simp) p).hasFDerivAt).const_mul s).smul_const _)
    have e : ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) +
        (s • fderiv ℝ A p).smulRight (EuclideanSpace.single i 1) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
        LinearMap.id + ((s • fderiv ℝ A p : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) :
          EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ).smulRight (EuclideanSpace.single i 1) := rfl
    rw [h1.fderiv, ContinuousLinearMap.det, e, LinearMap.det_id_add_smulRight]
    show 0 < 1 + s * fderiv ℝ A p (EuclideanSpace.single i 1)
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
      norm_num
    · nlinarith [mul_pos h (show 0 < 1 + fderiv ℝ A p (EuclideanSpace.single i 1) by
        linarith [hd p]), hs.2]
  obtain ⟨h1, h2⟩ := exists_isIsotopy hsm (fun p => by simp [hΦ]) hC
    (fun s p hp => by simp [hΦ, h0 p hp]) fun s hs =>
      ⟨CompactFamily.bijective hsm hC (fun s p hp => by simp [hΦ, h0 p hp]) (fun p => by simp [hΦ])
        (fun s hs p => (hdet s hs p).ne') hs, hdet s hs⟩
  exact ⟨_, h1, fun v => by rw [h2]; simp [hΦ]⟩

/-! ### The profiles -/

/-- The depth of the finger: `2` for `|x| ≤ 1` and `0` for `|x| ≥ 2`. -/
def dip (x : ℝ) : ℝ := 2 * (smoothTransition (x + 2) + smoothTransition (2 - x) - 1)

/-- The fading of the finger in the second coordinate: `1` at `y = 1` and `0` outside
`(-5, 3/2)`. -/
def fade (y : ℝ) : ℝ := smoothTransition ((y + 5) / 6) - smoothTransition (2 * y - 2)

/-- The fading in the third coordinate: `1` for `|z| ≤ 1/8` and `0` for `|z| ≥ 1/5`. -/
def level (z : ℝ) : ℝ := smoothTransition (2 - 64 * z ^ 2)

/-- The sideways motion: `y / 4` near zero and `0` for `|y| ≥ 1/3`. -/
def slide (y : ℝ) : ℝ := y / 4 * (smoothTransition (2 + 6 * y) + smoothTransition (2 - 6 * y) - 1)

/-- The direction of the sideways motion: `1` at the left wall of the finger, `-1` at the right
one. -/
def side (x : ℝ) : ℝ :=
  smoothTransition (x + 3) - 2 * smoothTransition ((x + 1) / 2) + smoothTransition (x - 2)

/-- The first coordinate of the finger. -/
def fingerX (x : ℝ) : ℝ := x + slide (1 - dip x) * side x

/-- The second coordinate of the finger. -/
def fingerY (x : ℝ) : ℝ := 1 - dip x

/-- The depth on the left and on the right half. -/
theorem dip_eq (x : ℝ) :
    (x ≤ 0 → dip x = 2 * smoothTransition (x + 2)) ∧
      (0 ≤ x → dip x = 2 * smoothTransition (2 - x)) := by
  constructor <;> intro h
  · rw [dip, smoothTransition.one_of_one_le (x := 2 - x) (by linarith)]
    ring
  · rw [dip, smoothTransition.one_of_one_le (x := x + 2) (by linarith)]
    ring

/-- The depth lies between `0` and `2`. -/
theorem dip_mem (x : ℝ) : dip x ∈ Icc (0 : ℝ) 2 := by
  rcases le_total x 0 with h | h
  · rw [(dip_eq x).1 h]
    exact ⟨by linarith [smoothTransition.nonneg (x + 2)],
      by linarith [smoothTransition.le_one (x + 2)]⟩
  · rw [(dip_eq x).2 h]
    exact ⟨by linarith [smoothTransition.nonneg (2 - x)],
      by linarith [smoothTransition.le_one (2 - x)]⟩

/-- The depth vanishes for `|x| ≥ 2`. -/
theorem dip_eq_zero {x : ℝ} (h : 2 ≤ |x|) : dip x = 0 := by
  rcases le_abs.1 h with h | h
  · rw [(dip_eq x).2 (by linarith), smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  · rw [(dip_eq x).1 (by linarith), smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- The slope of the depth. -/
theorem hasDerivAt_dip (x : ℝ) :
    HasDerivAt dip (2 * (deriv smoothTransition (x + 2) - deriv smoothTransition (2 - x))) x := by
  have h1 := (hasDerivAt_smoothTransition (x + 2)).comp x ((hasDerivAt_id x).add_const 2)
  have h2 := (hasDerivAt_smoothTransition (2 - x)).comp x ((hasDerivAt_id x).const_sub 2)
  refine (((h1.add h2).sub_const 1).const_mul 2).congr_deriv ?_
  ring

/-- The finger reaches the line `y = 0` at `x = ± 3/2` only. -/
theorem fingerY_eq_zero_iff {x : ℝ} : fingerY x = 0 ↔ x = -(3 / 2) ∨ x = 3 / 2 := by
  rcases le_total x 0 with h | h
  · rw [fingerY, (dip_eq x).1 h, show 1 - 2 * smoothTransition (x + 2) = 0 ↔
      smoothTransition (x + 2) = 1 / 2 from ⟨fun h => by linarith, fun h => by linarith⟩,
      smoothTransition_eq_half_iff]
    constructor
    · intro h
      exact Or.inl (by linarith)
    · rintro (h' | h') <;> linarith
  · rw [fingerY, (dip_eq x).2 h, show 1 - 2 * smoothTransition (2 - x) = 0 ↔
      smoothTransition (2 - x) = 1 / 2 from ⟨fun h => by linarith, fun h => by linarith⟩,
      smoothTransition_eq_half_iff]
    constructor
    · intro h
      exact Or.inr (by linarith)
    · rintro (h' | h') <;> linarith

/-- The slope of the sideways motion in the second coordinate. -/
def slideSlope (y : ℝ) : ℝ :=
  1 / 4 * (smoothTransition (2 + 6 * y) + smoothTransition (2 - 6 * y) - 1) +
    y / 4 * (6 * (deriv smoothTransition (2 + 6 * y) - deriv smoothTransition (2 - 6 * y)))

/-- The derivative of the sideways motion. -/
theorem hasDerivAt_slide (y : ℝ) : HasDerivAt slide (slideSlope y) y := by
  have h1 := (hasDerivAt_smoothTransition (2 + 6 * y)).comp y
    (((hasDerivAt_id y).const_mul 6).const_add 2)
  have h2 := (hasDerivAt_smoothTransition (2 - 6 * y)).comp y
    (((hasDerivAt_id y).const_mul 6).const_sub 2)
  refine (((hasDerivAt_id y).div_const 4).mul ((h1.add h2).sub_const 1)).congr_deriv ?_
  simp only [slideSlope, Function.comp_apply, id, Pi.add_apply]
  ring

/-- The sideways motion is small, and stops at `|y| = 1/3`. -/
theorem abs_slide_le (y : ℝ) : |slide y| ≤ 1 / 12 ∧ (1 / 3 ≤ |y| → slide y = 0) := by
  have h0 : 1 / 3 ≤ |y| → slide y = 0 := by
    intro h
    rcases le_abs.1 h with h | h
    · rw [slide, smoothTransition.one_of_one_le (x := 2 + 6 * y) (by linarith),
        smoothTransition.zero_of_nonpos (x := 2 - 6 * y) (by linarith)]
      ring
    · rw [slide, smoothTransition.zero_of_nonpos (x := 2 + 6 * y) (by linarith),
        smoothTransition.one_of_one_le (x := 2 - 6 * y) (by linarith)]
      ring
  refine ⟨?_, h0⟩
  rcases le_total (1 / 3) |y| with h | h
  · rw [h0 h]
    norm_num
  · have hb : |smoothTransition (2 + 6 * y) + smoothTransition (2 - 6 * y) - 1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [smoothTransition.nonneg (2 + 6 * y),
        smoothTransition.nonneg (2 - 6 * y), smoothTransition.le_one (2 + 6 * y),
        smoothTransition.le_one (2 - 6 * y)]
    rw [slide, abs_mul, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    nlinarith [abs_nonneg y, abs_nonneg (smoothTransition (2 + 6 * y) +
      smoothTransition (2 - 6 * y) - 1)]

/-- The sideways motion has the slope `1/4` at zero and nowhere a greater one. -/
theorem slideSlope_le (y : ℝ) : slideSlope y ≤ 1 / 4 ∧ slideSlope 0 = 1 / 4 := by
  constructor
  · have h1 : smoothTransition (2 + 6 * y) + smoothTransition (2 - 6 * y) - 1 ≤ 1 := by
      linarith [smoothTransition.le_one (2 + 6 * y), smoothTransition.le_one (2 - 6 * y)]
    have h2 :
        y * (deriv smoothTransition (2 + 6 * y) - deriv smoothTransition (2 - 6 * y)) ≤ 0 := by
      rcases le_total 0 y with h | h
      · rw [deriv_smoothTransition_of_one_le (x := 2 + 6 * y) (by linarith)]
        nlinarith [deriv_smoothTransition_nonneg (2 - 6 * y)]
      · rw [deriv_smoothTransition_of_one_le (x := 2 - 6 * y) (by linarith)]
        nlinarith [deriv_smoothTransition_nonneg (2 + 6 * y)]
    rw [slideSlope]
    linarith
  · rw [slideSlope, smoothTransition.one_of_one_le (by norm_num),
      smoothTransition.one_of_one_le (by norm_num)]
    norm_num

/-- The derivative of the direction of the sideways motion. -/
theorem hasDerivAt_side (x : ℝ) :
    HasDerivAt side (deriv smoothTransition (x + 3) - deriv smoothTransition ((x + 1) / 2) +
      deriv smoothTransition (x - 2)) x := by
  have h1 := (hasDerivAt_smoothTransition (x + 3)).comp x ((hasDerivAt_id x).add_const 3)
  have h2 := (hasDerivAt_smoothTransition ((x + 1) / 2)).comp x
    (((hasDerivAt_id x).add_const 1).div_const 2)
  have h3 := (hasDerivAt_smoothTransition (x - 2)).comp x ((hasDerivAt_id x).sub_const 2)
  refine ((h1.sub (h2.const_mul 2)).add h3).congr_deriv ?_
  ring

/-- The steepness of the walls of the finger. -/
def steep (x : ℝ) : ℝ :=
  2 * (deriv smoothTransition (x + 2) + deriv smoothTransition (2 - x))

/-- The steepness lies between `0` and `4`. -/
theorem steep_mem (x : ℝ) : steep x ∈ Icc (0 : ℝ) 4 := by
  have h1 := deriv_smoothTransition_nonneg (x + 2)
  have h2 := deriv_smoothTransition_nonneg (2 - x)
  have h3 := deriv_smoothTransition_le_two (x + 2)
  have h4 := deriv_smoothTransition_le_two (2 - x)
  rw [steep]
  rcases le_total x 0 with h | h
  · rw [deriv_smoothTransition_of_one_le (x := 2 - x) (by linarith)] at *
    exact ⟨by linarith, by linarith⟩
  · rw [deriv_smoothTransition_of_one_le (x := x + 2) (by linarith)] at *
    exact ⟨by linarith, by linarith⟩

/-- The slope of the second coordinate of the finger is minus the steepness on the left half and
the steepness on the right one. -/
theorem hasDerivAt_fingerY (x : ℝ) :
    (x ≤ 0 → HasDerivAt fingerY (-steep x) x) ∧ (0 ≤ x → HasDerivAt fingerY (steep x) x) := by
  have h := (hasDerivAt_dip x).const_sub 1
  constructor <;> intro hx
  · refine h.congr_deriv ?_
    rw [steep, deriv_smoothTransition_of_one_le (x := 2 - x) (by linarith)]
    ring
  · refine h.congr_deriv ?_
    rw [steep, deriv_smoothTransition_of_one_le (x := x + 2) (by linarith)]
    ring

/-- The slope of the first coordinate of the finger. -/
theorem hasDerivAt_fingerX (x : ℝ) :
    HasDerivAt fingerX (1 - slideSlope (fingerY x) * steep x) x := by
  have h := (hasDerivAt_id x).add (((hasDerivAt_slide (1 - dip x)).comp x
    ((hasDerivAt_dip x).const_sub 1)).mul (hasDerivAt_side x))
  refine h.congr_deriv ?_
  have e1 : slide (1 - dip x) * (deriv smoothTransition (x + 3) -
      deriv smoothTransition ((x + 1) / 2) + deriv smoothTransition (x - 2)) = 0 := by
    rcases le_or_gt |x| 1 with h1 | h1
    · obtain ⟨a, b⟩ := abs_le.1 h1
      have hd : dip x = 2 := by
        rw [dip, smoothTransition.one_of_one_le (by linarith),
          smoothTransition.one_of_one_le (by linarith)]
        norm_num
      rw [(abs_slide_le (1 - dip x)).2 (by rw [hd]; norm_num), zero_mul]
    · rcases le_or_gt 2 |x| with h2 | h2
      · rw [(abs_slide_le (1 - dip x)).2 (by rw [dip_eq_zero h2]; norm_num), zero_mul]
      · obtain ⟨a, b⟩ := abs_lt.1 h2
        rw [deriv_smoothTransition_of_one_le (x := x + 3) (by linarith),
          deriv_smoothTransition_of_nonpos (x := x - 2) (by linarith)]
        rcases lt_abs.1 h1 with h1 | h1
        · rw [deriv_smoothTransition_of_one_le (x := (x + 1) / 2) (by linarith)]
          ring
        · rw [deriv_smoothTransition_of_nonpos (x := (x + 1) / 2) (by linarith)]
          ring
  have e2 : (deriv smoothTransition (x + 2) - deriv smoothTransition (2 - x)) * side x =
      deriv smoothTransition (x + 2) + deriv smoothTransition (2 - x) := by
    rcases le_total x 0 with h1 | h1
    · rw [deriv_smoothTransition_of_one_le (x := 2 - x) (by linarith)]
      rcases le_or_gt x (-2) with h2 | h2
      · rw [deriv_smoothTransition_of_nonpos (x := x + 2) (by linarith)]
        ring
      · rcases le_or_gt (-1) x with h3 | h3
        · rw [deriv_smoothTransition_of_one_le (x := x + 2) (by linarith)]
          ring
        · rw [side, smoothTransition.one_of_one_le (x := x + 3) (by linarith),
            smoothTransition.zero_of_nonpos (x := (x + 1) / 2) (by linarith),
            smoothTransition.zero_of_nonpos (x := x - 2) (by linarith)]
          ring
    · rw [deriv_smoothTransition_of_one_le (x := x + 2) (by linarith)]
      rcases le_or_gt 2 x with h2 | h2
      · rw [deriv_smoothTransition_of_nonpos (x := 2 - x) (by linarith)]
        ring
      · rcases le_or_gt x 1 with h3 | h3
        · rw [deriv_smoothTransition_of_one_le (x := 2 - x) (by linarith)]
          ring
        · rw [side, smoothTransition.one_of_one_le (x := x + 3) (by linarith),
            smoothTransition.one_of_one_le (x := (x + 1) / 2) (by linarith),
            smoothTransition.zero_of_nonpos (x := x - 2) (by linarith)]
          ring
  simp only [Function.comp_apply]
  rw [e1, fingerY, steep]
  linear_combination (-(2 * slideSlope (1 - dip x))) * e2

/-- The finger never runs back, and where it stops sideways it is a wall. -/
theorem fingerX_slope_nonneg (x : ℝ) :
    0 ≤ 1 - slideSlope (fingerY x) * steep x ∧
      (1 - slideSlope (fingerY x) * steep x = 0 → steep x ≠ 0) := by
  obtain ⟨h1, h2⟩ := steep_mem x
  have h3 := (slideSlope_le (fingerY x)).1
  refine ⟨by nlinarith, fun h h0 => ?_⟩
  rw [h0] at h
  norm_num at h

/-- At the two crossings with the line `y = 0` the finger is perpendicular to it. -/
theorem finger_crossing :
    fingerX (-(3 / 2)) = -(3 / 2) ∧ fingerX (3 / 2) = 3 / 2 ∧ steep (-(3 / 2)) = 4 ∧
      steep (3 / 2) = 4 ∧ 1 - slideSlope (fingerY (-(3 / 2))) * steep (-(3 / 2)) = 0 ∧
      1 - slideSlope (fingerY (3 / 2)) * steep (3 / 2) = 0 := by
  have y1 : fingerY (-(3 / 2)) = 0 := fingerY_eq_zero_iff.2 (Or.inl rfl)
  have y2 : fingerY (3 / 2) = 0 := fingerY_eq_zero_iff.2 (Or.inr rfl)
  have s0 : slide 0 = 0 := by simp [slide]
  have d := smoothTransition_hasDerivAt_half.deriv
  have s1 : steep (-(3 / 2)) = 4 := by
    rw [steep, deriv_smoothTransition_of_one_le (x := 2 - -(3 / 2)) (by norm_num),
      show -(3 / 2 : ℝ) + 2 = 1 / 2 by norm_num, d]
    norm_num
  have s2 : steep (3 / 2) = 4 := by
    rw [steep, deriv_smoothTransition_of_one_le (x := 3 / 2 + 2) (by norm_num),
      show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num, d]
    norm_num
  refine ⟨?_, ?_, s1, s2, ?_, ?_⟩
  · rw [fingerX, show 1 - dip (-(3 / 2)) = 0 from y1, s0, zero_mul, add_zero]
  · rw [fingerX, show 1 - dip (3 / 2) = 0 from y2, s0, zero_mul, add_zero]
  · rw [y1, (slideSlope_le 0).2, s1]
    norm_num
  · rw [y2, (slideSlope_le 0).2, s2]
    norm_num

/-- Far from the origin the finger is the line `y = 1`. -/
theorem finger_eq_self {x : ℝ} (h : 2 ≤ |x|) : fingerX x = x ∧ fingerY x = 1 := by
  rw [fingerX, fingerY, dip_eq_zero h, (abs_slide_le (1 - 0)).2 (by norm_num)]
  constructor <;> ring

/-! ### The isotopy -/

/-- The box which contains the support of the isotopy. -/
def fingerBox : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | ∀ i, v i ∈ Icc ((![-3, -5, -(1 / 5)] : Fin 3 → ℝ) i) ((![3, 3 / 2, 1 / 5] : Fin 3 → ℝ) i)}

/-- The box is compact. -/
theorem isCompact_fingerBox : IsCompact fingerBox := by
  have h := (isCompact_univ_pi fun i : Fin 3 =>
    isCompact_Icc (a := (![-3, -5, -(1 / 5)] : Fin 3 → ℝ) i)
      (b := (![3, 3 / 2, 1 / 5] : Fin 3 → ℝ) i)).image (PiLp.continuous_toLp 2 _)
  convert h using 1
  ext v
  constructor
  · intro hv
    exact ⟨v.ofLp, fun i _ => hv i, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact fun i => hw i (mem_univ i)

/-- The fading vanishes outside its range. -/
theorem fade_eq_zero {y : ℝ} (h : y ∉ Icc (-5 : ℝ) (3 / 2)) : fade y = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rw [fade, smoothTransition.zero_of_nonpos (by linarith),
      smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · rw [fade, smoothTransition.one_of_one_le (by linarith),
      smoothTransition.one_of_one_le (by linarith), sub_self]

/-- The slope of the fading is at most `1/3`. -/
theorem exists_hasDerivAt_fade (y : ℝ) : ∃ d ≤ 1 / 3, HasDerivAt fade d y := by
  have h1 := (hasDerivAt_smoothTransition ((y + 5) / 6)).comp y
    (((hasDerivAt_id y).add_const 5).div_const 6)
  have h2 := (hasDerivAt_smoothTransition (2 * y - 2)).comp y
    (((hasDerivAt_id y).const_mul 2).sub_const 2)
  refine ⟨_, ?_, h1.sub h2⟩
  have h3 := deriv_smoothTransition_le_two ((y + 5) / 6)
  have h4 := deriv_smoothTransition_nonneg (2 * y - 2)
  linarith

/-- The fading in the third coordinate. -/
theorem level_facts (z : ℝ) : level z ∈ Icc (0 : ℝ) 1 ∧ (|z| ≤ 1 / 8 → level z = 1) ∧
    (z ∉ Icc (-(1 / 5) : ℝ) (1 / 5) → level z = 0) := by
  refine ⟨⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩, fun h => ?_, fun h => ?_⟩
  · have := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    exact smoothTransition.one_of_one_le (by linarith)
  · rw [mem_Icc, not_and_or, not_le, not_le] at h
    exact smoothTransition.zero_of_nonpos (by rcases h with h | h <;> nlinarith)

/-- The direction of the sideways motion vanishes for `|x| ≥ 3` and has slopes up to `4`. -/
theorem side_facts (x : ℝ) : (x ∉ Icc (-3 : ℝ) 3 → side x = 0) ∧
    |deriv smoothTransition (x + 3) - deriv smoothTransition ((x + 1) / 2) +
      deriv smoothTransition (x - 2)| ≤ 4 := by
  constructor
  · intro h
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [side, smoothTransition.zero_of_nonpos (by linarith),
        smoothTransition.zero_of_nonpos (by linarith),
        smoothTransition.zero_of_nonpos (by linarith)]
      ring
    · rw [side, smoothTransition.one_of_one_le (by linarith),
        smoothTransition.one_of_one_le (by linarith), smoothTransition.one_of_one_le (by linarith)]
      ring
  · have a1 := deriv_smoothTransition_nonneg (x + 3)
    have a2 := deriv_smoothTransition_nonneg ((x + 1) / 2)
    have a3 := deriv_smoothTransition_nonneg (x - 2)
    have b1 := deriv_smoothTransition_le_two (x + 3)
    have b2 := deriv_smoothTransition_le_two ((x + 1) / 2)
    have b3 := deriv_smoothTransition_le_two (x - 2)
    rw [abs_le]
    constructor <;> linarith

/-- The profiles are smooth. -/
theorem contDiff_profiles :
    ContDiff ℝ ∞ dip ∧ ContDiff ℝ ∞ fade ∧ ContDiff ℝ ∞ level ∧ ContDiff ℝ ∞ slide ∧
      ContDiff ℝ ∞ side := by
  have T : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact contDiff_const.mul
      (((T.comp (by fun_prop)).add (T.comp (by fun_prop))).sub contDiff_const)
  · exact (T.comp (by fun_prop)).sub (T.comp (by fun_prop))
  · exact T.comp (by fun_prop)
  · exact (contDiff_id.div_const 4).mul
      (((T.comp (by fun_prop)).add (T.comp (by fun_prop))).sub contDiff_const)
  · exact ((T.comp (by fun_prop)).sub (contDiff_const.mul (T.comp (by fun_prop)))).add
      (T.comp (by fun_prop))

/-- The finger is a smooth curve. -/
theorem contDiff_finger : ContDiff ℝ ∞ fingerX ∧ ContDiff ℝ ∞ fingerY := by
  obtain ⟨h1, -, -, h4, h5⟩ := contDiff_profiles
  exact ⟨contDiff_id.add ((h4.comp (contDiff_const.sub h1)).mul h5), contDiff_const.sub h1⟩

/-- **The finger.**  An isotopy of `ℝ³` with compact support moves the line `y = 1`, `z = 0` to the
finger; it keeps the third coordinate and does not depend on it near the plane `z = 0`. -/
theorem exists_finger :
    ∃ φ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsIsotopy fingerBox φ ∧
      (∀ v, φ 1 v 2 = v 2) ∧ (∀ x, φ 1 !₂[x, 1, 0] = !₂[fingerX x, fingerY x, 0]) ∧
      ∀ v t, |v 2| ≤ 1 / 8 → |v 2 + t| ≤ 1 / 8 →
        φ 1 (v + t • EuclideanSpace.single 2 1) = φ 1 v + t • EuclideanSpace.single 2 1 := by
  obtain ⟨hdip, hfade, hlevel, hslide, hside⟩ := contDiff_profiles
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 3) => v i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have hq : ∀ (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)), HasFDerivAt
      (fun v : EuclideanSpace ℝ (Fin 3) => v i) (EuclideanSpace.proj (𝕜 := ℝ) i) v := fun i v =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  have hbox : ∀ v : EuclideanSpace ℝ (Fin 3), v ∉ fingerBox →
      v 0 ∉ Icc (-3 : ℝ) 3 ∨ v 1 ∉ Icc (-5 : ℝ) (3 / 2) ∨ v 2 ∉ Icc (-(1 / 5) : ℝ) (1 / 5) := by
    intro v hv
    by_contra h
    simp only [not_or, not_not] at h
    refine hv fun i => ?_
    fin_cases i
    exacts [h.1, h.2.1, h.2.2]
  have hl : ∀ (f : ℝ → ℝ), ContDiff ℝ ∞ f → ∀ (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)),
      HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 3) => f (v i))
        (deriv f (v i) • EuclideanSpace.proj (𝕜 := ℝ) i) v := fun f hf i v =>
    ((hf.differentiable (by simp) (v i)).hasDerivAt).comp_hasFDerivAt v (hq i v)
  obtain ⟨φ, hφ, eφ⟩ := exists_isIsotopy_shear 1
    (A := fun v => -(fade (v 1) * (level (v 2) * dip (v 0))))
    ((hfade.comp (hp 1)).mul ((hlevel.comp (hp 2)).mul (hdip.comp (hp 0)))).neg
    isCompact_fingerBox (fun v hv => by
      rcases hbox v hv with h | h | h
      · rw [dip_eq_zero (by
          rw [mem_Icc, not_and_or, not_le, not_le] at h
          rcases h with h | h
          · exact le_abs.2 (Or.inr (by linarith))
          · exact le_abs.2 (Or.inl (by linarith)))]
        ring
      · rw [fade_eq_zero h]
        ring
      · rw [(level_facts _).2.2 h]
        ring) fun v => by
      rw [((hl fade hfade 1 v).fun_mul
        ((hl level hlevel 2 v).fun_mul (hl dip hdip 0 v))).fun_neg.fderiv]
      obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_fade (v 1)
      obtain ⟨l0, l1⟩ := (level_facts (v 2)).1
      obtain ⟨b0, b1⟩ := dip_mem (v 0)
      simp [hd'.deriv]
      nlinarith [mul_nonneg l0 b0, mul_le_mul l1 b1 b0 zero_le_one]
  obtain ⟨ψ, hψ, eψ⟩ := exists_isIsotopy_shear 0
    (A := fun v => slide (v 1) * (level (v 2) * side (v 0)))
    ((hslide.comp (hp 1)).mul ((hlevel.comp (hp 2)).mul (hside.comp (hp 0))))
    isCompact_fingerBox (fun v hv => by
      rcases hbox v hv with h | h | h
      · rw [(side_facts _).1 h]
        ring
      · rw [(abs_slide_le _).2 (by
          rw [mem_Icc, not_and_or, not_le, not_le] at h
          rcases h with h | h
          · exact le_abs.2 (Or.inr (by linarith))
          · exact le_abs.2 (Or.inl (by linarith)))]
        ring
      · rw [(level_facts _).2.2 h]
        ring) fun v => by
      rw [((hl slide hslide 1 v).fun_mul
        ((hl level hlevel 2 v).fun_mul (hl side hside 0 v))).fderiv]
      obtain ⟨l0, l1⟩ := (level_facts (v 2)).1
      have hs := abs_le.1 (abs_slide_le (v 1)).1
      have hk := abs_le.1 (side_facts (v 0)).2
      simp [(hasDerivAt_side (v 0)).deriv]
      generalize deriv smoothTransition (v 0 + 3) - deriv smoothTransition ((v 0 + 1) / 2) +
        deriv smoothTransition (v 0 - 2) = k at hk ⊢
      have h1 : |slide (v 1) * (level (v 2) * k)| ≤ 1 / 12 * (1 * 4) := by
        rw [abs_mul, abs_mul, abs_of_nonneg l0]
        gcongr
        · exact abs_le.2 hs
        · exact abs_le.2 hk
      linarith [(abs_le.1 h1).1]
  have hboxU : fingerBox ∪ fingerBox = fingerBox := union_self _
  refine ⟨fun s p => ψ s (φ s p), hboxU ▸ hψ.comp hφ, fun v => ?_, fun x => ?_, fun v t h1 h2 => ?_⟩
  · simp [eφ, eψ]
  · have hf : fade 1 = 1 := by
      rw [fade, smoothTransition.one_of_one_le (by norm_num),
        smoothTransition.zero_of_nonpos (by norm_num), sub_zero]
    have hc : level 0 = 1 := (level_facts 0).2.1 (by norm_num)
    have e : φ 1 !₂[x, 1, 0] = !₂[x, 1 - dip x, 0] := by
      rw [eφ]
      ext i
      fin_cases i <;> simp [hf, hc]
      ring
    show ψ 1 (φ 1 _) = _
    rw [e, eψ]
    ext i
    fin_cases i <;> simp [hc, fingerX, fingerY]
  · have l1 := (level_facts (v 2)).2.1 h1
    have l2 := (level_facts (v 2 + t)).2.1 h2
    ext i
    fin_cases i <;> simp [eφ, eψ, l1, l2]

end FurtherProofs.KuperbergExponent
