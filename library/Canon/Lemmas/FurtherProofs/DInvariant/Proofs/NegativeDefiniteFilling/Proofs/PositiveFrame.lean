import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.InstantonFloer.Closed.Proofs.FrameExists
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Domain.CollarFrame

/-!
# Positive frames

By Stiefel's theorem a closed connected oriented three-manifold has a positive frame, to which the
frames of collars and bicollars are completed.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.exists_isPositiveFrame`: the frame.
-/

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

/-- A closed connected oriented three-manifold has a positive frame. -/
theorem exists_isPositiveFrame (K : BordismB.ClosedOrientedManifold 3) [ConnectedSpace K.carrier] :
    ∃ e : ∀ y : K.carrier, EuclideanSpace ℝ (Fin 3) →L[ℝ] TangentSpace (𝓡 3) y,
      IsPositiveFrame K.orientation e :=
  ⟨_, isPositiveFrame_frameMap
    (Classical.choice (InstantonFloer.Closed.nonempty_orientedFrame K.orientation))⟩

end FurtherProofs.DInvariant.FloerAnalysis

end
