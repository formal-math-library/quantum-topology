/-
Transport of a connection in coordinates along segments.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.TransportDependence
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Frame
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Transport along segments

The segments are traversed with a smooth step, so that they may be composed with other paths.

## Main definitions

* `FurtherProofs.PropertyP.segmentTransport α p r`: the transport from `p` to `r`.
-/

open scoped ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The transport of the connection `α` along the segment from `p` to `r`. -/
def segmentTransport (α : F → F →L[ℝ] ℍ[ℝ]) (p r : F) : ℍ[ℝ] :=
  transport (fun s => α (p + Real.smoothTransition s • (r - p))
    (deriv Real.smoothTransition s • (r - p))) 1

variable {α : F → F →L[ℝ] ℍ[ℝ]} {W : Set F} {p r : F}

theorem add_smoothTransition_smul_mem_segment (p r : F) (s : ℝ) :
    p + Real.smoothTransition s • (r - p) ∈ segment ℝ p r := by
  rw [segment_eq_image']
  exact ⟨_, ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩, rfl⟩

/-- A connection along a segment. -/
theorem IsConnectionOn.isImaginaryPath_segment (hα : IsConnectionOn α W) (h : segment ℝ p r ⊆ W) :
    IsImaginaryPath fun s => α (p + Real.smoothTransition s • (r - p))
      (deriv Real.smoothTransition s • (r - p)) where
  continuous := (hα.contDiffOn.continuousOn.comp_continuous
    (f := fun s => p + Real.smoothTransition s • (r - p))
    (continuous_const.add (Real.smoothTransition.continuous.smul continuous_const))
      fun s => h (add_smoothTransition_smul_mem_segment p r s)).clm_apply
        (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).smul continuous_const)
  re s := hα.re _ _ (h (add_smoothTransition_smul_mem_segment p r s))

theorem norm_segmentTransport (hα : IsConnectionOn α W) (h : segment ℝ p r ⊆ W) :
    ‖segmentTransport α p r‖ = 1 :=
  (hα.isImaginaryPath_segment h).norm_transport 1

theorem segmentTransport_self (α : F → F →L[ℝ] ℍ[ℝ]) (p : F) : segmentTransport α p p = 1 := by
  have h : (fun s => α (p + Real.smoothTransition s • (p - p))
      (deriv Real.smoothTransition s • (p - p))) = 0 := funext fun s => by simp
  rw [segmentTransport, h, transport_const_zero]

end FurtherProofs.PropertyP
