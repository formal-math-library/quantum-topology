/-
The mirror image of a framed link is its official image under a reflection.
-/
import Canon.Lemmas.Knot.Framed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Surgery.VectorFramed
import Canon.Other.Proofs.Lemmas.Knot.FramedMirror
import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Published3.Knot.FramedImage

/-!
# The mirror image of a framed link

`Canon.SpatialFramedLink.mirrorImage` reflects the curves and the framings of a framed link of
period one in the horizontal plane.  The official `Published3.framedImage` is the image of a framed
link of period `2π` under any diffeomorphism.  For the reflection in the horizontal plane the two
agree, after the change of parameter `t ↦ t / 2π`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

open Canon FurtherProofs.DInvariant.Knot.FramedLink

/-- The reflection in the horizontal plane as a diffeomorphism of space. -/
def zReflectionDiffeo :
    EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
  zReflectionEquiv.toDiffeomorph

/-- **The mirror image of a framed link is the official image under the reflection in the
horizontal plane**, for every framed link of period one and every numbering of its components. -/
theorem ofPeriodOneFramed_mirrorImage (F : SpatialFramedLink) {n : ℕ}
    (e : Fin n ≃ Fin F.numComponents) :
    ofPeriodOneFramed F.mirrorImage e =
      framedImage zReflectionDiffeo (ofPeriodOneFramed F e) := by
  refine Knot.FramedLink.ext' (fun i t => rfl) fun i t => ?_
  change Link.zReflection _ = fderiv ℝ zReflectionEquiv _ _
  rw [zReflectionEquiv.fderiv]
  rfl

end Published3.Links
