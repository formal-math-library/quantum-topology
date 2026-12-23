/-
Chords of a closed curve divided by their length in the parameter.
-/
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Chords of a closed curve

The chord from `s` to `t` of a curve of period `2π` is divided so that it tends to the velocity as
`t → s` and to its opposite as `t → s + 2π`.

## Main definitions and results

* `GoldmanTuraev.dividedDiff`: the divided difference of a curve, from its velocity.
* `GoldmanTuraev.chord`: the chord.
* `GoldmanTuraev.chord_eq_smul`: it is a positive multiple of the difference of the values.
-/

open Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace GoldmanTuraev

/-- The mean of the velocity over the segment between two parameters. -/
def dividedDiff (V : ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ∫ u in (0 : ℝ)..1, V (p.1 + u * (p.2 - p.1))

/-- The chord of a curve of period `2π`, from its velocity. -/
def chord (V : ℝ → EuclideanSpace ℝ (Fin 2)) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  dividedDiff V p - dividedDiff V (p.1 + 2 * π, p.2)

/-- The factor between the chord and the difference of the values. -/
def chordFactor (p : ℝ × ℝ) : ℝ := 2 * π / ((p.2 - p.1) * (2 * π - (p.2 - p.1)))

theorem chordFactor_pos {p : ℝ × ℝ} (h : p.2 - p.1 ∈ Ioo 0 (2 * π)) : 0 < chordFactor p := by
  have := Real.two_pi_pos
  have := h.1
  have : 0 < 2 * π - (p.2 - p.1) := by linarith [h.2]
  unfold chordFactor
  positivity

theorem continuousAt_chordFactor {p : ℝ × ℝ} (h : p.2 - p.1 ∈ Ioo 0 (2 * π)) :
    ContinuousAt chordFactor p := by
  have h1 : (p.2 - p.1) * (2 * π - (p.2 - p.1)) ≠ 0 :=
    mul_ne_zero h.1.ne' (by linarith [h.2] : (0 : ℝ) < 2 * π - (p.2 - p.1)).ne'
  exact continuousAt_const.div (by fun_prop) h1

variable {Z V : ℝ → EuclideanSpace ℝ (Fin 2)}

theorem continuous_dividedDiff (hV : Continuous V) : Continuous (dividedDiff V) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (p : ℝ × ℝ) u => V (p.1 + u * (p.2 - p.1))) (by fun_prop) 0 1

theorem continuous_chord (hV : Continuous V) : Continuous (chord V) :=
  (continuous_dividedDiff hV).sub ((continuous_dividedDiff hV).comp (by fun_prop))

theorem sub_smul_dividedDiff (hZ : ∀ t, HasDerivAt Z (V t) t) (hV : Continuous V) (p : ℝ × ℝ) :
    (p.2 - p.1) • dividedDiff V p = Z p.2 - Z p.1 := by
  rw [dividedDiff, ← intervalIntegral.integral_smul, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => Z (p.1 + u * (p.2 - p.1))) (fun u _ => ?_)
    (Continuous.intervalIntegrable (by fun_prop) 0 1)]
  · simp
  · simpa [Function.comp_def] using HasDerivAt.scomp u (hZ _)
      (((hasDerivAt_id u).mul_const (p.2 - p.1)).const_add p.1)

variable (hZ : ∀ t, HasDerivAt Z (V t) t) (hV : Continuous V)
  (hper : Function.Periodic Z (2 * π))

include hZ hV hper

/-- Away from coinciding parameters the chord is a multiple of the difference of the values. -/
theorem chord_eq_smul {p : ℝ × ℝ} (h : p.2 - p.1 ≠ 0) (h' : p.2 - p.1 ≠ 2 * π) :
    chord V p = chordFactor p • (Z p.2 - Z p.1) := by
  have e1 := sub_smul_dividedDiff hZ hV p
  have e2 := sub_smul_dividedDiff hZ hV (p.1 + 2 * π, p.2)
  simp only [hper p.1] at e2
  rw [chord, ← inv_smul_smul₀ h (dividedDiff V p), e1, ← inv_smul_smul₀
    (show p.2 - (p.1 + 2 * π) ≠ 0 from fun e => h' (by linarith)) (dividedDiff V (_, _)), e2,
    ← sub_smul]
  congr 1
  unfold chordFactor
  have : p.2 - (p.1 + 2 * π) ≠ 0 := fun e => h' (by linarith)
  have : 2 * π - (p.2 - p.1) ≠ 0 := fun e => h' (by linarith)
  field_simp
  ring

omit hZ hV hper in
theorem dividedDiff_self (s : ℝ) : dividedDiff V (s, s) = V s := by simp [dividedDiff]

theorem chord_self (s : ℝ) : chord V (s, s) = V s := by
  have e := sub_smul_dividedDiff hZ hV (s + 2 * π, s)
  simp only [hper s, sub_self, smul_eq_zero] at e
  rw [chord, dividedDiff_self, e.resolve_left (by linarith [Real.two_pi_pos]), sub_zero]

theorem chord_add_period (s : ℝ) : chord V (s, s + 2 * π) = -V (s + 2 * π) := by
  have e := sub_smul_dividedDiff hZ hV (s, s + 2 * π)
  simp only [hper s, sub_self, smul_eq_zero] at e
  rw [chord, dividedDiff_self, e.resolve_left (by linarith [Real.two_pi_pos]), zero_sub]

end GoldmanTuraev

end
