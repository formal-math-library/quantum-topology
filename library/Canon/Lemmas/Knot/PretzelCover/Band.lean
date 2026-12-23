/-
The branch set of the double cover of a pretzel knot by three refilled fibres.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The branch set of the double cover of a pretzel knot

The product of the 2-sphere `{(ζ, s) | ‖ζ‖² + s² = 1}` with the circle covers the 3-sphere twice,
branched along two circles.  Three discs about equatorial points are refilled; below, their
images carry the three bands of a pretzel knot.  This file gives the formulas of the branch set.

## Main definitions

* `Knot.PretzelCover.outerPoint`: the covering map of the 3-sphere by the product, as a formula.
* `Knot.PretzelCover.bandPoint`: the strand of a band over the parameter `a ∈ [-1, 1]`.
* `Knot.PretzelCover.branchSet`: two circles outside the bands and six strands.
-/

open Real

noncomputable section

namespace Knot.PretzelCover

/-- The point of `ℝ⁴` over `(ζ, s)` in the 2-sphere and `(a, b)` in the circle; the coordinates are
those of `ζ √(1 - a²/4)`, then `s b`, then `√(1 + 3 s²) a / 2`. -/
def outerPoint (ζ : ℂ) (s a b : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[ζ.re * √(1 - a ^ 2 / 4), ζ.im * √(1 - a ^ 2 / 4), s * b, √(1 + 3 * s ^ 2) * a / 2]

/-- The direction of the centre of the `i`-th disc on the equator. -/
def bandAngle (i : Fin 3) : ℝ := 2 * π * (i : ℕ) / 3

/-- The longitude coordinate of the `i`-th disc: the point with disc coordinate `w`. -/
def discLongitude (σ : ℝ) (i : Fin 3) (w : ℂ) : ℂ :=
  (√(1 - (σ * w.im) ^ 2) : ℂ) * Circle.exp (bandAngle i + w.re)

/-- Half the distance of the two strands from the middle of a band, at the parameter `a`; it tends
to one so slowly at `± 1` that `a` is flat as a function of it there. -/
def strandRadius (a : ℝ) : ℝ :=
  if a ^ 2 < 1 then 1 - 1 / (2 * (1 - log (1 - a ^ 2))) else 1

/-- The share of the twisting of a band that is done at the parameter `a`, read from `a = 1`. -/
def twistShare (a : ℝ) : ℝ := smoothTransition (1 / 2 - a)

/-- The disc coordinate of a strand of a band with `p` half twists. -/
def strandCoord (p : ℤ) (ε a : ℝ) : ℂ :=
  ((ε * strandRadius a / 2 : ℝ) : ℂ) * Circle.exp (p * π * twistShare a)

/-- The point of the strand `ε = ± 1` of the `i`-th band at the parameter `a ∈ [-1, 1]`. -/
def bandPoint (σ : ℝ) (p : Fin 3 → ℤ) (i : Fin 3) (ε a : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  outerPoint (discLongitude σ i (strandCoord (p i) ε a)) (σ * (strandCoord (p i) ε a).im) a
    (√(1 - a ^ 2))

/-- The branch set: the two circles outside the three bands and the six strands of the bands. -/
def branchSet (σ : ℝ) (p : Fin 3 → ℤ) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {x | ∃ (t : ℝ) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      (∀ (i : Fin 3) (k : ℤ), 1 / 2 ≤ |t - bandAngle i + 2 * π * k|) ∧
      x = outerPoint (Circle.exp t) 0 ε 0} ∪
  {x | ∃ (i : Fin 3) (ε a : ℝ), (ε = 1 ∨ ε = -1) ∧ a ∈ Set.Icc (-1 : ℝ) 1 ∧
      x = bandPoint σ p i ε a}

theorem sq_discLongitude {σ : ℝ} {i : Fin 3} {w : ℂ} (h : (σ * w.im) ^ 2 ≤ 1) :
    ‖discLongitude σ i w‖ ^ 2 + (σ * w.im) ^ 2 = 1 := by
  rw [discLongitude, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sqrt_nonneg _), sq_sqrt (by linarith)]
  ring

/-- The point over a point of the product lies on the 3-sphere. -/
theorem norm_outerPoint {ζ : ℂ} {s a b : ℝ} (h : ‖ζ‖ ^ 2 + s ^ 2 = 1) (h' : a ^ 2 + b ^ 2 = 1) :
    ‖outerPoint ζ s a b‖ = 1 := by
  have hζ : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hq : 0 ≤ 1 - a ^ 2 / 4 := by nlinarith [sq_nonneg b, sq_nonneg a]
  have h2 : ‖outerPoint ζ s a b‖ ^ 2 = 1 := by
    simp only [EuclideanSpace.norm_sq_eq, outerPoint, Fin.sum_univ_four, norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow, div_pow, sq_sqrt hq,
      sq_sqrt (show (0 : ℝ) ≤ 1 + 3 * s ^ 2 by positivity)]
    linear_combination (1 - a ^ 2 / 4) * hζ + (1 - a ^ 2 / 4) * h + s ^ 2 * h'
  calc ‖outerPoint ζ s a b‖ = √(‖outerPoint ζ s a b‖ ^ 2) := (sqrt_sq (norm_nonneg _)).symm
    _ = 1 := by rw [h2, sqrt_one]

theorem strandRadius_of_one {a : ℝ} (h : 1 ≤ a ^ 2) : strandRadius a = 1 := if_neg (not_lt.2 h)

theorem half_le_strandRadius (a : ℝ) : 1 / 2 ≤ strandRadius a := by
  unfold strandRadius
  split_ifs with h
  · have hl : log (1 - a ^ 2) ≤ 0 := log_nonpos (by linarith) (by linarith [sq_nonneg a])
    have : (1 : ℝ) / (2 * (1 - log (1 - a ^ 2))) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]
      linarith
    linarith
  · norm_num

theorem strandRadius_le_one (a : ℝ) : strandRadius a ≤ 1 := by
  unfold strandRadius
  split_ifs with h
  · have hl : log (1 - a ^ 2) ≤ 0 := log_nonpos (by linarith) (by linarith [sq_nonneg a])
    have : (0 : ℝ) ≤ 1 / (2 * (1 - log (1 - a ^ 2))) := div_nonneg one_pos.le (by linarith)
    linarith
  · exact le_rfl

end Knot.PretzelCover
