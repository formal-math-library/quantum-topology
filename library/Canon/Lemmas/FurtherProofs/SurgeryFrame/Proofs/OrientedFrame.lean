/-
Smooth positive frames of closed connected oriented three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.SurgeryFrame.OrientedFrame
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.Exists

/-!
# Oriented frames of three-manifolds

## Main results

* `FurtherProofs.SurgeryFrame.nonempty_orientedFrame`: a closed connected oriented three-manifold
  has a smooth positive frame.
-/

open InstantonFloer.Closed
open scoped Manifold ContDiff

namespace FurtherProofs.SurgeryFrame

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- **Stiefel's theorem**, for frames: a closed connected oriented three-manifold has an oriented
frame. -/
theorem nonempty_orientedFrame [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) : Nonempty (OrientedFrame o) := by
  let N : BordismB.ClosedOrientedManifold 3 := { carrier := M, orientation := o }
  have : ConnectedSpace N.carrier := ‹ConnectedSpace M›
  obtain ⟨A, hA, hc⟩ := exists_coframe N
  obtain ⟨f, hf⟩ := exists_isLocalFrameOn (M := M) A hA hc
  exact nonempty_orientedFrame_of_isLocalFrameOn o hf

end FurtherProofs.SurgeryFrame
