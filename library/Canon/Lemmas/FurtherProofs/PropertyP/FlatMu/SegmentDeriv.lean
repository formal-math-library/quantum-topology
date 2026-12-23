/-
The first variation of the transport along a segment.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.FlatLine

/-!
# The first variation of transports along segments

## Main definition

* `FurtherProofs.PropertyP.segmentTransportDeriv`: the first variation.

## Main result

* `FurtherProofs.PropertyP.hasDerivAt_segmentTransport`
-/

open scoped ContDiff Quaternion
open Set

noncomputable section

namespace FurtherProofs.PropertyP

section Segment

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {α β : F → F →L[ℝ] ℍ[ℝ]} {W : Set F}
  {p r : F}

/-- The first variation of the transport along a segment. -/
def segmentTransportDeriv (α β : F → F →L[ℝ] ℍ[ℝ]) (p r : F) : ℍ[ℝ] :=
  transportDeriv (fun s => α (p + Real.smoothTransition s • (r - p))
    (deriv Real.smoothTransition s • (r - p))) fun s => β (p + Real.smoothTransition s • (r - p))
      (deriv Real.smoothTransition s • (r - p))

theorem hasDerivAt_segmentTransport (hα : IsConnectionOn α W) (hβ : IsConnectionOn β W)
    (h : segment ℝ p r ⊆ W) : HasDerivAt (fun t : ℝ => segmentTransport (α + t • β) p r)
      (segmentTransportDeriv α β p r) 0 :=
  (hα.isImaginaryPath_segment h).hasDerivAt_transport_add_smul (hβ.isImaginaryPath_segment h)

end Segment

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P → N}

theorem formPullback_add_smul (B a : ι → N → ℍ[ℝ]) (t : ℝ) :
    formPullback he p (B + t • a) = formPullback he p B + t • formPullback he p a := by
  ext1 x
  ext1 v
  simp only [formPullback_apply, Pi.add_apply, Pi.smul_apply, smul_add, Finset.sum_add_distrib,
    _root_.add_apply, _root_.smul_apply, Finset.smul_sum, smul_comm t]

end FurtherProofs.PropertyP
