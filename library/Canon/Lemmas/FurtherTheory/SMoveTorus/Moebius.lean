/-
The map of the plane which makes the circles about 2 and 4 concentric.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# The band of a standard sphere with three holes

The circles of radius `1 / 2` about `2` and `4` separate the points `3 - √3 / 2` and
`3 + √3 / 2` from one another.  The quotient of the distances to these two points is constant on
each of the circles, so the Moebius map which takes them to `0` and `∞` takes the circles to
concentric ones and the reflection in the line `re z = 3` to the inversion in the unit circle.

## Main definitions

* `BordismPresentation.ModularFunctor.bandMap`: the map.
* `BordismPresentation.ModularFunctor.bandRadius`: the smaller of the two radii, `2 - √3`.

## Main results

* `BordismPresentation.ModularFunctor.norm_bandMap_eq`: the circles.
* `BordismPresentation.ModularFunctor.bandMap_reflect`: the reflection.
* `BordismPresentation.ModularFunctor.bandMap_ofReal_neg`: the segment between the circles goes
  to the negative real axis.
-/

open scoped ComplexConjugate

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- Half the distance of the two limit points. -/
def limitOffset : ℝ :=
  √3 / 2

/-- The map which takes `3 - √3 / 2` to `0` and `3 + √3 / 2` to `∞`. -/
def bandMap (z : ℂ) : ℂ :=
  (z - (3 - limitOffset : ℝ)) / (z - (3 + limitOffset : ℝ))

/-- The radius of the image of the circle about `2`. -/
def bandRadius : ℝ :=
  2 - √3

theorem limitOffset_sq : limitOffset ^ 2 = 3 / 4 := by
  rw [limitOffset, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem limitOffset_mem : 4 / 5 < limitOffset ∧ limitOffset < 9 / 10 := by
  have h : (0 : ℝ) ≤ limitOffset := div_nonneg (Real.sqrt_nonneg 3) two_pos.le
  constructor <;> nlinarith [limitOffset_sq]

theorem bandRadius_eq : bandRadius = 2 * (1 - limitOffset) := by
  rw [bandRadius, limitOffset]
  ring

theorem bandRadius_pos : 0 < bandRadius := by
  rw [bandRadius_eq]
  linarith [limitOffset_mem.2]

theorem bandRadius_lt_one : bandRadius < 1 := by
  rw [bandRadius_eq]
  linarith [limitOffset_mem.1]

/-- The square of the distance to a real point, from the distance to the centre. -/
theorem norm_sub_ofReal_sq {c r : ℝ} {z : ℂ} (h : ‖z - (c : ℂ)‖ = r) (p : ℝ) :
    ‖z - (p : ℂ)‖ ^ 2 = r ^ 2 + (c - p) * (2 * z.re - c - p) := by
  rw [← h, Complex.sq_norm, Complex.sq_norm]
  simp [Complex.normSq_apply]
  ring

/-- The circle about `2` goes to the circle of radius `bandRadius`. -/
theorem norm_bandMap_eq {z : ℂ} (hz : ‖z - 2‖ = 1 / 2) : ‖bandMap z‖ = bandRadius := by
  have h : ‖z - ((2 : ℝ) : ℂ)‖ = 1 / 2 := by simpa using hz
  have h1 := norm_sub_ofReal_sq h (3 - limitOffset)
  have h2 := norm_sub_ofReal_sq h (3 + limitOffset)
  have hre : z.re - 2 ≤ 1 / 2 ∧ -(1 / 2) ≤ z.re - 2 := by
    have := (Complex.abs_re_le_norm (z - 2)).trans_eq hz
    simpa [and_comm] using abs_le.1 this
  have hne : z - ((3 + limitOffset : ℝ) : ℂ) ≠ 0 := fun h0 => by
    have : z.re = 3 + limitOffset := by simpa [sub_eq_zero] using congrArg Complex.re h0
    linarith [limitOffset_mem.1]
  rw [bandMap, norm_div, div_eq_iff (norm_ne_zero_iff.2 hne), ← sq_eq_sq₀ (norm_nonneg _)
    (mul_nonneg bandRadius_pos.le (norm_nonneg _)), mul_pow, h1, h2, bandRadius_eq]
  linear_combination (-4 * limitOffset ^ 2 + 8 * limitOffset * z.re - 16 * limitOffset -
    8 * z.re + 21) * limitOffset_sq

/-- The reflection in the line `re z = 3` goes to the inversion in the unit circle. -/
theorem bandMap_reflect (z : ℂ) : bandMap (6 - conj z) = (conj (bandMap z))⁻¹ := by
  simp only [bandMap, map_div₀, map_sub, Complex.conj_ofReal, inv_div]
  rw [show 6 - conj z - ((3 - limitOffset : ℝ) : ℂ) =
      -(conj z - ((3 + limitOffset : ℝ) : ℂ)) by push_cast; ring,
    show 6 - conj z - ((3 + limitOffset : ℝ) : ℂ) =
      -(conj z - ((3 - limitOffset : ℝ) : ℂ)) by push_cast; ring, neg_div_neg_eq]

/-- Between the two limit points the real axis goes to the negative real axis. -/
theorem bandMap_ofReal_neg {x : ℝ} (h₁ : 3 - limitOffset < x) (h₂ : x < 3 + limitOffset) :
    ∃ t < (0 : ℝ), bandMap x = t :=
  ⟨(x - (3 - limitOffset)) / (x - (3 + limitOffset)), div_neg_of_pos_of_neg (by linarith)
    (by linarith), by simp [bandMap]⟩

/-- The segment between the circles lies between the limit points. -/
theorem mem_band_of_mem_segment {x : ℝ} (h₁ : 5 / 2 ≤ x) (h₂ : x ≤ 7 / 2) :
    3 - limitOffset < x ∧ x < 3 + limitOffset :=
  ⟨by linarith [limitOffset_mem.1], by linarith [limitOffset_mem.1]⟩

/-- The first hole goes to the positive real axis, inside the band. -/
theorem bandMap_zero_mem : ∃ t ∈ Set.Ioo bandRadius 1, bandMap 0 = t := by
  refine ⟨(3 - limitOffset) / (3 + limitOffset), ⟨?_, ?_⟩, ?_⟩
  · rw [bandRadius_eq, lt_div_iff₀ (by linarith [limitOffset_mem.1])]
    nlinarith [limitOffset_mem.1, limitOffset_mem.2, limitOffset_sq]
  · rw [div_lt_one (by linarith [limitOffset_mem.1])]
    linarith [limitOffset_mem.1]
  · simp only [bandMap, zero_sub, neg_div_neg_eq, Complex.ofReal_div]

end BordismPresentation.ModularFunctor

end
