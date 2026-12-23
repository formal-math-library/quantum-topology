/-
The orientation of a slice.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Basic

/-!
# The orientation of a slice

A slice is oriented by its frame.

## Main definitions

* `FurtherProofs.MonopoleKnot.SliceDatum.orientation D`: the orientation.
* `FurtherProofs.MonopoleKnot.SliceDatum.orientedFrame D`: the frame, which is positive.
-/

open Manifold Module Set
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

/-- The orientation of the slice for which its frame is positive. -/
def orientation (D : SliceDatum) : Manifold.Orientation (𝓡 3) D.Slice where
  toFun y := ((D.isLocalFrameOn.toBasisAt (mem_univ y)).reindex
    (finCongr finrank_euclideanSpace_fin.symm)).orientation
  locally_const := Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin
    (fun y => D.isLocalFrameOn.toBasisAt (mem_univ y)) fun i => by
      simp only [IsLocalFrameOn.toBasisAt_coe]
      exact (contMDiffOn_univ.1 (D.isLocalFrameOn.contMDiffOn i)).continuous

/-- The frame of the slice is positive. -/
abbrev orientedFrame (D : SliceDatum) : OrientedFrame D.orientation :=
  ⟨D.frame, D.isLocalFrameOn, fun _ => rfl⟩

end FurtherProofs.MonopoleKnot.SliceDatum
