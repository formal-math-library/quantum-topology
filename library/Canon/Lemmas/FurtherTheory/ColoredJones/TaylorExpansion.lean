/-
All-order estimates from analyticity at the origin.
-/
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# All-order estimates from analyticity

A function that is analytic at `0`, evaluated along a sequence `h N → 0` and multiplied by a
prefactor `a N`, differs from the partial sums of its Taylor series by at most a constant times
`|a N| |h N|^(M+1)`.  With `φ = exp ∘ g` this gives the prefactor and series of a generalised
volume conjecture.

## Main results

* `FurtherTheory.exists_taylor_bound`
* `FurtherTheory.exists_expansion_bound`
* `FurtherTheory.exists_expansion_bound_exp`
-/

noncomputable section

open Filter
open scoped Topology

namespace FurtherTheory

/-- The Taylor series at `0` of a function of one complex variable. -/
def taylorSeriesAtZero (φ : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun χ => iteratedDeriv χ φ 0 / χ.factorial

/-- The constant coefficient of the Taylor series is the value at `0`. -/
theorem constantCoeff_taylorSeriesAtZero (φ : ℂ → ℂ) :
    PowerSeries.constantCoeff (taylorSeriesAtZero φ) = φ 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, taylorSeriesAtZero, PowerSeries.coeff_mk]
  simp

/-- Near `0` an analytic function differs from its Taylor sum up to degree `M` by a multiple of
`|y|^(M+1)`. -/
theorem exists_taylor_bound {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) (M : ℕ) :
    ∃ E : ℝ, ∀ᶠ y in 𝓝 (0 : ℂ),
      ‖φ y - ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (taylorSeriesAtZero φ) * y ^ χ‖ ≤
        E * ‖y‖ ^ (M + 1) := by
  have hp := hφ.hasFPowerSeriesAt
  obtain ⟨E, hE⟩ := (hp.isBigO_sub_partialSum_pow (M + 1)).bound
  refine ⟨E, hE.mono fun y hy => ?_⟩
  have e : (FormalMultilinearSeries.ofScalars ℂ
      fun n => iteratedDeriv n φ 0 / n.factorial).partialSum (M + 1) y =
        ∑ χ ∈ Finset.range (M + 1), PowerSeries.coeff χ (taylorSeriesAtZero φ) * y ^ χ :=
    Finset.sum_congr rfl fun χ _ => by
      simp [taylorSeriesAtZero, mul_comm]
  rw [zero_add, e, norm_pow, norm_norm] at hy
  exact hy

/-- Along `h N → 0` and with a prefactor `a N` the Taylor series gives estimates to all orders. -/
theorem exists_expansion_bound {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ 0) {h : ℕ → ℂ}
    (hh : Tendsto h atTop (𝓝 0)) (a : ℕ → ℂ) (M : ℕ) :
    ∃ E : ℝ, ∀ᶠ N : ℕ in atTop,
      ‖a N * φ (h N) -
          a N * ∑ χ ∈ Finset.range (M + 1),
            PowerSeries.coeff χ (taylorSeriesAtZero φ) * h N ^ χ‖ ≤
        E * ‖a N‖ * ‖h N‖ ^ (M + 1) := by
  obtain ⟨E, hE⟩ := exists_taylor_bound hφ M
  refine ⟨E, (hh.eventually hE).mono fun N hN => ?_⟩
  rw [← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_left hN (norm_nonneg _)).trans (le_of_eq (by ring))

/-- The form of the generalised volume conjecture: for `g` analytic at `0` the numbers
`h^(δ/2) exp (c / h + g h)` have the prefactor `h^(δ/2) exp (c / h)` and a series that does not
depend on `N`, with constant coefficient `exp (g 0) ≠ 0`. -/
theorem exists_expansion_bound_exp {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) {h : ℕ → ℂ}
    (hh : Tendsto h atTop (𝓝 0)) (δ : ℤ) (c : ℂ) :
    PowerSeries.constantCoeff (taylorSeriesAtZero fun y => Complex.exp (g y)) ≠ 0 ∧
      ∀ M : ℕ, ∃ E : ℝ, ∀ᶠ N : ℕ in atTop,
        ‖h N ^ ((δ : ℂ) / 2) * Complex.exp (c / h N + g (h N)) -
            h N ^ ((δ : ℂ) / 2) * Complex.exp (c / h N) *
              ∑ χ ∈ Finset.range (M + 1),
                PowerSeries.coeff χ (taylorSeriesAtZero fun y => Complex.exp (g y)) * h N ^ χ‖ ≤
          E * ‖h N ^ ((δ : ℂ) / 2) * Complex.exp (c / h N)‖ * ‖h N‖ ^ (M + 1) := by
  refine ⟨by rw [constantCoeff_taylorSeriesAtZero]; exact Complex.exp_ne_zero _, fun M => ?_⟩
  obtain ⟨E, hE⟩ :=
    exists_expansion_bound hg.cexp hh (fun N => h N ^ ((δ : ℂ) / 2) * Complex.exp (c / h N)) M
  exact ⟨E, hE.mono fun N hN => by rwa [Complex.exp_add, ← mul_assoc]⟩

end FurtherTheory
