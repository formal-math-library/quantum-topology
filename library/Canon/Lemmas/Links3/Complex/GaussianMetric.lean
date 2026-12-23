/-
The function `e^{-|z|²}` is not the squared absolute value of an entire function.
-/
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# The Gaussian is no squared absolute value of an entire function

* `Published3.not_norm_sq_mul_exp_eq_one`: `|u|² e^{|z|²} = 1` has no entire solution `u`.
* `Published3.contMDiff_exp_norm_sq`: the functions `e^{c|z|²}` are smooth.
-/

open Filter
open scoped ContDiff Manifold Topology

namespace Published3

/-- There is no entire function `u` with `|u(z)|² e^{|z|²} = 1`: it would tend to zero at infinity
and vanish by Liouville's theorem. -/
theorem not_norm_sq_mul_exp_eq_one {u : ℂ → ℂ} (hu : Differentiable ℂ u) :
    ¬ ∀ z, ‖u z‖ ^ 2 * Real.exp (‖z‖ ^ 2) = 1 := fun h => by
  have h1 : ∀ z, ‖u z‖ ^ 2 = Real.exp (-‖z‖ ^ 2) := fun z => by
    rw [Real.exp_neg, eq_inv_of_mul_eq_one_left (h z)]
  have h2 : Tendsto (fun z => ‖u z‖ ^ 2) (cocompact ℂ) (𝓝 0) := by
    rw [funext h1]
    exact Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)
  have h3 : Tendsto u (cocompact ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa [Real.sqrt_sq (norm_nonneg _)] using h2.sqrt
  have h4 := h1 0
  rw [hu.eq_const_of_tendsto_cocompact h3] at h4
  simp at h4

/-- The functions `e^{c|z|²}` are smooth. -/
theorem contMDiff_exp_norm_sq (c : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun z : ℂ => Real.exp (c * ‖z‖ ^ 2) :=
  (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_norm_sq ℝ))).contMDiff

end Published3
