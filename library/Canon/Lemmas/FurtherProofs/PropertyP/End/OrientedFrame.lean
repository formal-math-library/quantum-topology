/-
Frames of three-manifolds and orientations.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Manifold.Orientation.Frame

/-!
# Frames are positive in an orientation

A smooth frame of a three-manifold determines an orientation in which it is positive.

## Main results

* `FurtherProofs.PropertyP.exists_orientedFrame`: the oriented frame.
-/

open Set InstantonFloer.Closed
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- A frame is positive in an orientation. -/
theorem exists_orientedFrame {f : Fin 3 → (x : N) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :
    ∃ (o : Manifold.Orientation (𝓡 3) N) (e : OrientedFrame o), e.toFun = f :=
  ⟨⟨_, Manifold.Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin
    (fun y => hf.toBasisAt (mem_univ y)) fun i => by
      simp only [IsLocalFrameOn.toBasisAt_coe]
      exact (contMDiffOn_univ.1 (hf.contMDiffOn i)).continuous⟩, ⟨f, hf, fun _ => rfl⟩, rfl⟩

end FurtherProofs.PropertyP
