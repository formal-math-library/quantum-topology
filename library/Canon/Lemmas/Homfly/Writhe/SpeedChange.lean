/-
Changing the speed of a closed curve to a given positive periodic density.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Changes of parameter with given density

For a positive periodic density some change of parameter of degree one has, up to a factor, this
density as derivative, and its inverse is smooth.

## Main results

* `Homfly.Writhe.exists_speedChange`: the change of parameter and its inverse.
-/

noncomputable section

namespace Homfly.Writhe

open Set Filter
open scoped ContDiff

/-- A change of parameter `Θ` of degree one with derivative a multiple of a given positive
periodic density, and its inverse `φ`. -/
theorem exists_speedChange {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (hper : Function.Periodic ρ 1)
    (hpos : ∀ t, 0 < ρ t) :
    ∃ φ Θ : ℝ → ℝ, ∃ k > (0 : ℝ), ContDiff ℝ ∞ φ ∧ (∀ s, 0 < deriv φ s) ∧
      (∀ s, φ (s + 1) = φ s + 1) ∧ (∀ t, φ (Θ t) = t) ∧ ∀ t, HasDerivAt Θ (k * ρ t) t := by
  have hI : 0 < ∫ x in (0 : ℝ)..1, ρ x :=
    intervalIntegral.intervalIntegral_pos_of_pos (hρ.continuous.intervalIntegrable _ _)
      (fun x => hpos x) one_pos
  set k : ℝ := (∫ x in (0 : ℝ)..1, ρ x)⁻¹ with hk
  have hk0 : 0 < k := inv_pos.2 hI
  set Θ : ℝ → ℝ := fun t => k * ∫ x in (0 : ℝ)..t, ρ x with hΘ
  have hd : ∀ t, HasDerivAt Θ (k * ρ t) t := fun t =>
    ((hρ.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul k
  have hd' : deriv Θ = fun t => k * ρ t := funext fun t => (hd t).deriv
  have hΘc : ContDiff ℝ ∞ Θ := by
    rw [contDiff_infty_iff_deriv, hd']
    exact ⟨fun t => (hd t).differentiableAt, contDiff_const.mul hρ⟩
  have hΘpos : ∀ t, 0 < deriv Θ t := fun t => by rw [hd']; exact mul_pos hk0 (hpos t)
  have hΘ1 : ∀ t, Θ (t + 1) = Θ t + 1 := fun t => by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hρ.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
      (hρ.continuous.intervalIntegrable t (t + 1))
    have h2 : ∫ x in t..t + 1, ρ x = ∫ x in (0 : ℝ)..1, ρ x := by
      simpa using hper.intervalIntegral_add_eq t 0
    simp only [hΘ, ← h1, h2, mul_add, hk, inv_mul_cancel₀ hI.ne']
  have hmono : StrictMono Θ := strictMono_of_deriv_pos hΘpos
  have hsurj : Function.Surjective Θ := fun y => by
    have hp : Function.Periodic (fun t => Θ t - t) 1 := fun t => by simp only [hΘ1]; ring
    have hz : ∀ j : ℤ, Θ j = Θ 0 + j := fun j => by
      have := hp.int_mul j 0
      simp only [zero_add, mul_one, sub_zero] at this
      linarith
    have hj := hz (⌊y - Θ 0⌋ + 1)
    push_cast at hj
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc
      (show ((⌊y - Θ 0⌋ : ℤ) : ℝ) ≤ ⌊y - Θ 0⌋ + 1 by linarith) hΘc.continuous.continuousOn
      (show y ∈ Icc _ _ from ⟨by rw [hz]; linarith [Int.floor_le (y - Θ 0)],
        by rw [hj]; linarith [Int.lt_floor_add_one (y - Θ 0)]⟩)
    exact ⟨x, hx⟩
  have hinv : ∀ s, Θ (Function.invFun Θ s) = s := fun s =>
    MonotoneInterpolation.apply_invFun (hsurj s)
  refine ⟨Function.invFun Θ, Θ, k, hk0,
    contDiff_iff_contDiffAt.2 fun s => MonotoneInterpolation.contDiffAt_invFun hΘc hΘpos (hsurj s),
    fun s => MonotoneInterpolation.deriv_invFun_pos hΘc hΘpos (hsurj s),
    fun s => hmono.injective (by rw [hinv, hΘ1, hinv]),
    fun t => hmono.injective (hinv _), hd⟩

end Homfly.Writhe
