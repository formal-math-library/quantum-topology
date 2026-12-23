/-
The flow of negative operators.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Flow.Negative
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndAdjoint

/-!
# The flow of negative operators

* `FurtherProofs.PropertyP.boundedFlow_neg_of_intertwines`: the spectral flow of the negative
  operators on another space.
-/

namespace FurtherProofs.PropertyP

open FarTopology.InstantonClosed SpectralFlow

section Hilbert

variable {X 𝓗 X' 𝓗' : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] [CompleteSpace 𝓗]
  [NormedAddCommGroup X'] [NormedSpace ℝ X'] [CompleteSpace X']
  [NormedAddCommGroup 𝓗'] [InnerProductSpace ℝ 𝓗'] [CompleteSpace 𝓗']
  {j T : X →L[ℝ] 𝓗} {j' T' : X' →L[ℝ] 𝓗'} {U : 𝓗 ≃ₗᵢ[ℝ] 𝓗'} {K L : 𝓗 →L[ℝ] 𝓗}
  {K' L' : 𝓗' →L[ℝ] 𝓗'}

/-- **The flow of negative operators** on another space. -/
theorem boundedFlow_neg_of_intertwines (hT : CompactResolvent j T) (hT' : CompactResolvent j' T')
    (hi : Intertwines j (-T) j' T' U 0) (hK : ∀ v, K' (U v) = -U (K v))
    (hL : ∀ v, L' (U v) = -U (L v)) (hKs : K ∈ symmOps 𝓗) (hLs : L ∈ symmOps 𝓗)
    (hKs' : K' ∈ symmOps 𝓗') (hLs' : L' ∈ symmOps 𝓗')
    (hKi : Function.Injective (perturbed j T K)) (hLi : Function.Injective (perturbed j T L)) :
    boundedFlow j' T' K' L' = -boundedFlow j T K L := by
  have h1 : ∀ {K : 𝓗 →L[ℝ] 𝓗} {K' : 𝓗' →L[ℝ] 𝓗'}, (∀ v, K' (U v) = -U (K v)) →
      0 + conjOp U K' = -K := fun hK => ContinuousLinearMap.ext fun v => by
    rw [zero_add, conjOp_apply, hK, map_neg, U.symm_apply_apply, _root_.neg_apply]
  rw [← hi.boundedFlow_map (compactResolvent_neg hT) hT' hKs' hLs', h1 hK, h1 hL]
  exact MonopoleKnot.boundedFlow_neg hT hKs hLs
    ((CompactResolvent.eigenCount_singleton_zero hT.injective hKi).trans
      (CompactResolvent.eigenCount_singleton_zero hT.injective hLi).symm)

end Hilbert

end FurtherProofs.PropertyP
