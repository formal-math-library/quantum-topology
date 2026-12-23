/-
Derivatives of all orders of an integral with parameters.
-/
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Derivatives of all orders under the integral

An integral with parameters has continuous derivatives up to an order, and they may be taken under
the integral, if those of the integrand have integrable bounds that do not depend on the parameters.

## Main results

* `FurtherProofs.InstantonKnot.hasFTaylorSeriesUpToOn_integral`: the theorem.
* `FurtherProofs.InstantonKnot.iteratedFDeriv_integral`: the derivatives.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace FurtherProofs.InstantonKnot

variable {P W R : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [MeasurableSpace R] {μ : Measure R} {O : Set P} {n : ℕ} {f : R → P → W}
  {g : ℕ → R → ℝ}

/-- **Derivatives of all orders under the integral.** -/
theorem hasFTaylorSeriesUpToOn_integral (hO : IsOpen O) (hf : ∀ᵐ r ∂μ, ContDiffOn ℝ n (f r) O)
    (hm : ∀ k ≤ n, ∀ p ∈ O, AEStronglyMeasurable (fun r => iteratedFDeriv ℝ k (f r) p) μ)
    (hg : ∀ k ≤ n, Integrable (g k) μ)
    (hb : ∀ k ≤ n, ∀ᵐ r ∂μ, ∀ p ∈ O, ‖iteratedFDeriv ℝ k (f r) p‖ ≤ g k r) :
    HasFTaylorSeriesUpToOn n (fun p => ∫ r, f r p ∂μ)
      (fun p k => ∫ r, iteratedFDeriv ℝ k (f r) p ∂μ) O where
  zero_eq p hp := by
    refine ((continuousMultilinearCurryFin0 ℝ P W).toContinuousLinearEquiv.integral_comp_comm
      fun r => iteratedFDeriv ℝ 0 (f r) p).symm.trans ?_
    simp
  fderivWithin k hk p hp := by
    have hk' : k < n := mod_cast hk
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => P) W
    have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (hO.mem_nhds hp)
      (F := fun q r => iteratedFDeriv ℝ k (f r) q)
      (F' := fun q r => e (iteratedFDeriv ℝ (k + 1) (f r) q)) (bound := g (k + 1))
      (eventually_of_mem (hO.mem_nhds hp) (hm k hk'.le))
      ((hg k hk'.le).mono' (hm k hk'.le p hp) ((hb k hk'.le).mono fun r h => h p hp))
      (e.continuous.comp_aestronglyMeasurable (hm (k + 1) hk' p hp))
      ((hb (k + 1) hk').mono fun r h q hq => (e.norm_map _).trans_le (h q hq))
      (hg (k + 1) hk') (hf.mono fun r h q hq =>
        ((h.contDiffAt (hO.mem_nhds hq)).differentiableAt_iteratedFDeriv hk).hasFDerivAt)
    have h2 := ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) (μ := μ)
      (F := P →L[ℝ] P [×k]→L[ℝ] W) e.toContinuousLinearEquiv
      fun r => iteratedFDeriv ℝ (k + 1) (f r) p
    exact (h.congr_fderiv h2).hasFDerivWithinAt
  cont k hk := by
    have hk' : k ≤ n := mod_cast hk
    exact continuousOn_of_dominated (hm k hk') (fun p hp => (hb k hk').mono fun r h => h p hp)
      (hg k hk') (hf.mono fun r h => (h.continuousOn_iteratedFDerivWithin hk hO.uniqueDiffOn).congr
        fun p hp => (iteratedFDerivWithin_of_isOpen k hO hp).symm)

/-- The derivatives of an integral. -/
theorem iteratedFDeriv_integral (hO : IsOpen O) (hf : ∀ᵐ r ∂μ, ContDiffOn ℝ n (f r) O)
    (hm : ∀ k ≤ n, ∀ p ∈ O, AEStronglyMeasurable (fun r => iteratedFDeriv ℝ k (f r) p) μ)
    (hg : ∀ k ≤ n, Integrable (g k) μ)
    (hb : ∀ k ≤ n, ∀ᵐ r ∂μ, ∀ p ∈ O, ‖iteratedFDeriv ℝ k (f r) p‖ ≤ g k r) {k : ℕ} (hk : k ≤ n)
    {p : P} (hp : p ∈ O) :
    iteratedFDeriv ℝ k (fun p => ∫ r, f r p ∂μ) p = ∫ r, iteratedFDeriv ℝ k (f r) p ∂μ := by
  rw [← iteratedFDerivWithin_of_isOpen k hO hp]
  exact ((hasFTaylorSeriesUpToOn_integral hO hf hm hg hb).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (mod_cast hk) hO.uniqueDiffOn hp).symm

end FurtherProofs.InstantonKnot
