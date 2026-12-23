/-
Smooth paths of distinct points and of nonzero numbers in the plane.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Order.Interval.Set.Infinite

/-!
# Moving points and vectors in the plane

Two numberings of distinct points of `ℂ` are joined by the segments between them bent by
`i t u (1 - u)`: for all but finitely many `t` the points stay distinct on the way.

## Main results

* `Lasagna.EndLinkModel.exists_bend`: the bend can be as small as one likes.
* `Lasagna.EndLinkModel.norm_bentPoint_le`: how far the moving points get.
* `Lasagna.EndLinkModel.turnPath`: a smooth path between nonzero numbers avoiding zero.
-/

open scoped ContDiff
open Set

noncomputable section

namespace Lasagna.EndLinkModel

/-- The point at time `u` between `a` and `b`, with bend `t`. -/
def bentPoint (t u : ℝ) (a b : ℂ) : ℂ :=
  a + ((u : ℂ) + Complex.I * (t * u * (1 - u) : ℝ)) * (b - a)

/-- The bent point starts at `a`. -/
@[simp] theorem bentPoint_zero (t : ℝ) (a b : ℂ) : bentPoint t 0 a b = a := by simp [bentPoint]

/-- The bent point ends at `b`. -/
@[simp] theorem bentPoint_one (t : ℝ) (a b : ℂ) : bentPoint t 1 a b = b := by simp [bentPoint]

/-- How far the bent point gets. -/
theorem norm_bentPoint_le {t u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (a b : ℂ) :
    ‖bentPoint t u a b‖ ≤ (1 - u) * ‖a‖ + u * ‖b‖ + |t| * (u * (1 - u)) * ‖b - a‖ := by
  obtain ⟨h0, h1⟩ := hu
  have e : bentPoint t u a b = ((1 - u : ℝ) : ℂ) * a + (u : ℂ) * b +
      Complex.I * (t * u * (1 - u) : ℝ) * (b - a) := by
    simp [bentPoint]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 h1)]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
  · rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg h0 (sub_nonneg.2 h1) : (0 : ℝ) ≤ u * (1 - u))]

/-- **A small bend keeps the points distinct.** -/
theorem exists_bend {m : ℕ} {a b : Fin m → ℂ} (ha : Function.Injective a)
    (hb : Function.Injective b) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, |t| ≤ ε ∧ ∀ u ∈ Icc (0 : ℝ) 1, Function.Injective fun i => bentPoint t u (a i) (b i) := by
  let P : Fin m × Fin m → ℂ := fun q => (a q.1 - a q.2) / ((a q.1 - a q.2) - (b q.1 - b q.2))
  have hfin : (range fun q => (P q).im / ((P q).re * (1 - (P q).re))).Finite := finite_range _
  obtain ⟨t, ht, hnot⟩ := (Ioo_infinite hε).exists_notMem_finite hfin
  refine ⟨t, by rw [abs_of_pos ht.1]; exact ht.2.le, fun u hu i j h => ?_⟩
  by_contra hij
  rcases eq_or_lt_of_le hu.1 with rfl | h0
  · exact hij (ha (by simpa using h))
  rcases eq_or_lt_of_le hu.2 with rfl | h1
  · exact hij (hb (by simpa using h))
  have hA : a i - a j ≠ 0 := sub_ne_zero.2 fun e => hij (ha e)
  simp only [bentPoint] at h
  set p : ℂ := (u : ℂ) + Complex.I * (t * u * (1 - u) : ℝ) with hp
  have hre : p.re = u := by simp [hp]
  have him : p.im = t * u * (1 - u) := by simp [hp]
  have hmul : p * ((a i - a j) - (b i - b j)) = a i - a j := by linear_combination -h
  have hne : (a i - a j) - (b i - b j) ≠ 0 := fun e => hA (by rw [← hmul, e, mul_zero])
  refine hnot ⟨(i, j), ?_⟩
  have hP : P (i, j) = p := by
    simp only [P]
    rw [div_eq_iff hne, hmul]
  have hu' : u * (1 - u) ≠ 0 := mul_ne_zero h0.ne' ((sub_pos.2 h1).ne')
  show (P (i, j)).im / ((P (i, j)).re * (1 - (P (i, j)).re)) = t
  rw [hP, hre, him, mul_assoc, mul_div_cancel_right₀ _ hu']

/-- The bent point is smooth in time. -/
theorem contDiff_bentPoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ}
    (hu : ContDiff ℝ ∞ u) (t : ℝ) (a b : ℂ) : ContDiff ℝ ∞ fun x => bentPoint t (u x) a b := by
  unfold bentPoint
  exact contDiff_const.add ((((Complex.ofRealCLM.contDiff.comp hu)).add (contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul hu).mul (contDiff_const.sub hu))))).mul contDiff_const)

/-- The path between the numbers `a` and `b` along a logarithmic spiral. -/
def turnPath (u : ℝ) (a b : ℂ) : ℂ := a * Complex.exp ((u : ℂ) * Complex.log (b / a))

/-- The spiral starts at `a`. -/
@[simp] theorem turnPath_zero (a b : ℂ) : turnPath 0 a b = a := by simp [turnPath]

/-- The spiral ends at `b`. -/
theorem turnPath_one {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) : turnPath 1 a b = b := by
  simp [turnPath, Complex.exp_log (div_ne_zero hb ha), mul_div_cancel₀ _ ha]

/-- The spiral avoids zero. -/
theorem turnPath_ne_zero {a : ℂ} (ha : a ≠ 0) (u : ℝ) (b : ℂ) : turnPath u a b ≠ 0 :=
  mul_ne_zero ha (Complex.exp_ne_zero _)

/-- The spiral is smooth in time. -/
theorem contDiff_turnPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℝ}
    (hu : ContDiff ℝ ∞ u) (a b : ℂ) : ContDiff ℝ ∞ fun x => turnPath (u x) a b :=
  contDiff_const.mul (Complex.contDiff_exp.comp
    ((Complex.ofRealCLM.contDiff.comp hu).mul contDiff_const))

end Lasagna.EndLinkModel

end
