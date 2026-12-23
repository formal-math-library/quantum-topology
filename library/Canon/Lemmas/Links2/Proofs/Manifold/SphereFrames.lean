/-
The frames of the sphere as tuples of vectors.
-/
import Canon.Manifold.Models.SphereFrames
import Canon.Published2.SphereFrames.Homeomorph

/-!
# The frames of the sphere

The proofs read the frames of the unit sphere as tuples of vectors of the ambient space, as the
official notions do.

## Main results

* `Published2.Links.Manifold.sphereFrames_eq`: the spaces of tuples agree.
* `Published2.Links.Manifold.coe_sphereFrameHomeomorph`: so do the homeomorphisms from the bundle of
  frames.
-/

open _root_.Manifold.ClosedBall

namespace Published2.Links.Manifold

/-- **The frames of the sphere** of the proofs are the official ones. -/
theorem sphereFrames_eq (n : ℕ) : SphereFrames n = sphereFrames n :=
  Set.ext fun _ => ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩

/-- **The frame bundle of the sphere.** The homeomorphisms send a frame to the same tuple. -/
theorem coe_sphereFrameHomeomorph {n : ℕ}
    (p : _root_.Manifold.OrientedFrameBundle (_root_.Manifold.sphereOrientation n)) :
    (_root_.Manifold.ClosedBall.sphereFrameHomeomorph n p).1 =
      (Published2.sphereFrameHomeomorph n p).1 :=
  rfl

end Published2.Links.Manifold
