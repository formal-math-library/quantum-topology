import Canon.Other.Proofs.HopfAlgebra.ThreeModular
import Canon.Published3.Hopf.InvariantIntegral

/-!
# The two forms of an invariant integral

The invariant integrals of the two parts of the library on a Hopf algebra are the same linear forms, and so
are those normalised by a two-tensor.
-/

open TensorProduct

namespace Published3.Links.InvariantIntegral

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]

/-- A linear form is an invariant integral in one sense exactly when it is one in the other. -/
theorem isInvariantIntegral_iff {σ : H →ₗ[k] k} :
    Canon.IsInvariantIntegral σ ↔ Published3.IsInvariantIntegral k σ :=
  ⟨fun h => ⟨h.isLeftIntegral, h.mul_comm⟩, fun h => ⟨h.integral, h.apply_mul⟩⟩

/-- The invariant integrals normalised by a two-tensor are the same linear forms. -/
theorem isNormalisedInvariantIntegral_iff {R : H ⊗[k] H} {σ : H →ₗ[k] k} :
    Canon.IsNormalisedInvariantIntegral R σ ↔ Published3.IsNormalisedInvariantIntegral k R σ :=
  ⟨fun h => ⟨isInvariantIntegral_iff.1 h.toIsInvariantIntegral, h.normalised⟩,
    fun h => ⟨isInvariantIntegral_iff.2 h.toIsInvariantIntegral, h.map_monodromy⟩⟩

end Published3.Links.InvariantIntegral
