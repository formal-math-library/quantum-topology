/-
There are countably many gauge transformations up to those of phases which are real functions.
-/
import Canon.MonopoleFloer.Configuration
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Countably many gauge transformations

On a closed three-manifold two gauge transformations which are near each other differ by the
exponential of an imaginary function.  The continuous functions have a countable basis, so up to
such exponentials there are countably many gauge transformations.

## Main result

* `FurtherProofs.MonopoleKnot.exists_countable_gaugeGroup`.
-/

open scoped Manifold ContDiff
open Set Manifold MonopoleFloer

namespace FurtherProofs.MonopoleKnot

/-- **Countably many gauge transformations** represent all, up to exponentials of functions. -/
theorem exists_countable_gaugeGroup (Y : Type*) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] :
    ∃ G ⊆ gaugeGroup Y, G.Countable ∧ ∀ g ∈ gaugeGroup Y, ∃ h ∈ G, ∃ f : Y → ℝ,
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ y, g y = Complex.exp (f y * Complex.I) * h y := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨t, hts, ht, hst⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {φ : C(Y, ℂ) | ⇑φ ∈ gaugeGroup Y}).exists_countable_dense_subset
  refine ⟨(fun φ : C(Y, ℂ) => ⇑φ) '' t, image_subset_iff.2 hts, ht.image _, fun g hg => ?_⟩
  let φ : C(Y, ℂ) := ⟨g, hg.1.continuous⟩
  have hφ : φ ∈ closure t := hst hg
  obtain ⟨h, hh, hgh⟩ := Metric.mem_closure_iff.1 hφ 1 one_pos
  have hh1 : ⇑h ∈ gaugeGroup Y := hts hh
  have h0 (y : Y) : h y ≠ 0 := norm_ne_zero_iff.1 ((hh1.2 y).trans_ne one_ne_zero)
  have h1 (y : Y) : g y / h y ∈ Complex.slitPlane := by
    have h2 : ‖g y - h y‖ < 1 := (dist_eq_norm (φ y) (h y)).symm.trans_lt
      ((ContinuousMap.dist_apply_le_dist y).trans_lt hgh)
    have h3 : ‖g y / h y - 1‖ < 1 := by rwa [div_sub_one (h0 y), norm_div, hh1.2 y, div_one]
    simpa using Complex.mem_slitPlane_of_norm_lt_one h3
  refine ⟨h, mem_image_of_mem _ hh, fun y => (Complex.log (g y / h y)).im, fun y => ?_, fun y => ?_⟩
  · have h2 : ContDiffAt ℂ ∞ (fun z : ℂ × ℂ => Complex.log (z.1 / z.2)) (g y, h y) :=
      (Complex.contDiffAt_log (h1 y)).comp (g y, h y)
        (ContDiffAt.div contDiffAt_fst contDiffAt_snd (h0 y))
    exact ContDiffAt.comp_contMDiffAt (f := fun y => (g y, h y))
      (Complex.imCLM.contDiff.contDiffAt.comp _ (h2.restrict_scalars ℝ))
        ((hg.1 y).prodMk_space (hh1.1 y))
  · have h2 := Complex.norm_mul_exp_arg_mul_I (g y / h y)
    rw [norm_div, hg.2, hh1.2, div_one, Complex.ofReal_one, one_mul] at h2
    show g y = Complex.exp ((Complex.log (g y / h y)).im * Complex.I) * h y
    rw [Complex.log_im, h2, div_mul_cancel₀ _ (h0 y)]

end FurtherProofs.MonopoleKnot
