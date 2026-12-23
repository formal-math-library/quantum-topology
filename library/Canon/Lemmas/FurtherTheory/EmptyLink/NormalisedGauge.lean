/-
Functions without zeros, divided by their norms.
-/
import Canon.InstantonFloer.Closed.Connection
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Functions without zeros, divided by their norms

* `FurtherTheory.EmptyLink.inv_norm_smul_mem_gaugeGroup`: the quotient is a gauge transformation.
-/

open InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion

namespace FurtherTheory.EmptyLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {b : Form M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A smooth function without zeros divided by its norm is a gauge transformation. -/
theorem inv_norm_smul_mem_gaugeGroup {s : M → ℍ[ℝ]} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s)
    (h0 : ∀ x, s x ≠ 0) : (fun x => ‖s x‖⁻¹ • s x) ∈ gaugeGroup M := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have hn : ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ (fun y => ‖s y‖⁻¹) x :=
      ((contDiffAt_norm ℝ (h0 x)).inv (norm_ne_zero_iff.2 (h0 x))).comp_contMDiffAt (hs x)
    exact hn.smul (hs x)
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h0 x))]

end FurtherTheory.EmptyLink
