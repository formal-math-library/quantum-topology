/-
The argument and the zeros of the theta function of the square lattice.
-/
import Canon.Analysis.Complex.TopologicalRecursion.NonperturbativeKernel
import Canon.Lemmas.TopologicalRecursion.SquareLatticeTheta
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The theta function of the square lattice along lines

## Main results

* `FurtherTheory.TorusRoot.exists_thetaArgument_eq`: the argument `ζ` modulo the lattice.
* `FurtherTheory.TorusRoot.jacobiTheta₂_add_period`: the zeros are periodic.
* `FurtherTheory.TorusRoot.exists_jacobiTheta₂_ne_zero`: the function has other values than zero on
  every piece of a line.
-/

noncomputable section

open Filter Set TopologicalRecursion
open scoped Topology Real

namespace FurtherTheory.TorusRoot

/-- The argument of the theta functions modulo the lattice. -/
theorem exists_thetaArgument_eq (a b ħ : ℂ) : ∃ m n : ℤ,
    thetaArgument !![Complex.I] (fun _ => a) (fun _ => b) ħ =
      fun _ => (2 * π * Complex.I * ħ)⁻¹ * (b - Complex.I * a) + m + n * Complex.I := by
  have h : (2 * π * Complex.I * ħ)⁻¹ • ((fun _ => b) - !![Complex.I].mulVec fun _ => a) =
      fun _ : Fin 1 => (2 * π * Complex.I * ħ)⁻¹ * (b - Complex.I * a) := by
    funext i
    fin_cases i
    simp [dotProduct]
  rw [thetaArgument, h]
  generalize (2 * π * Complex.I * ħ)⁻¹ * (b - Complex.I * a) = w
  refine ⟨-⌊w.re⌋, ⌊-w.im⌋, funext fun i => ?_⟩
  fin_cases i
  have h1 : ((Int.fract w.re : ℝ) : ℂ) = w.re - ⌊w.re⌋ := by rw [Int.fract]; push_cast; rfl
  have h2 : ((Int.fract (-w.im) : ℝ) : ℂ) = -w.im - ⌊-w.im⌋ := by rw [Int.fract]; push_cast; rfl
  have h3 := Complex.re_add_im w
  simp
  rw [h1, h2]
  linear_combination h3

/-- The zeros of the theta function are periodic. -/
theorem jacobiTheta₂_add_period (z τ : ℂ) (m n : ℤ) :
    jacobiTheta₂ (z + m + n * τ) τ = 0 ↔ jacobiTheta₂ z τ = 0 := by
  have h1 : Function.Periodic (fun z => jacobiTheta₂ z τ = 0) 1 := fun z => by
    simp only [jacobiTheta₂_add_left]
  have h2 : Function.Periodic (fun z => jacobiTheta₂ z τ = 0) τ := fun z => by
    simp only [jacobiTheta₂_add_left', mul_eq_zero, Complex.exp_ne_zero, false_or]
  have h3 := h1.int_mul m z
  rw [mul_one] at h3
  exact Iff.of_eq ((h2.int_mul n (z + m)).trans h3)

/-- On every piece of a line the theta function has other values than zero. -/
theorem exists_jacobiTheta₂_ne_zero {q : ℂ} (hq : q ≠ 0) (w : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo 0 ε, jacobiTheta₂ (w + q * t) Complex.I ≠ 0 := by
  by_contra! h
  have h1 : AnalyticOnNhd ℂ (fun z => jacobiTheta₂ (w + q * z) Complex.I) univ := fun z _ =>
    Differentiable.analyticAt (fun z => (differentiableAt_jacobiTheta₂_fst _ (by simp)).comp z
      (by fun_prop)) z
  have h2 : ∃ᶠ z in 𝓝[≠] ((ε / 2 : ℝ) : ℂ), jacobiTheta₂ (w + q * z) Complex.I = 0 := by
    have h3 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (ε / 2)) (𝓝[≠] ((ε / 2 : ℝ) : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht h =>
          ht (Complex.ofReal_injective h)⟩
    refine h3.frequently (Eventually.frequently ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (half_pos hε) (half_lt_self hε))]
      with t ht
    exact h t ht
  have h4 := congrFun (h1.eq_of_frequently_eq (g := fun _ => 0) analyticOnNhd_const h2) (-w / q)
  simp only [mul_div_cancel₀ _ hq, add_neg_cancel] at h4
  exact SquareLatticeTheta.jacobiTheta₂_zero_ne_zero h4

end FurtherTheory.TorusRoot

end
