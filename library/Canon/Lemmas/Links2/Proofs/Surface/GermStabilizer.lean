import Canon.Bridge.Proofs.Surface.DehnLickorish.Capping
import Canon.Lemmas.Links2.Proofs.Surface.MarkedMappingClassGroup
import Canon.Published2.DiffeoGroupNear

/-!
# The diffeomorphisms that are the identity near a curve

The proofs about Dehn twists call germ stabiliser of a simple closed curve the group of the
orientation preserving diffeomorphisms that are the identity near each point of the curve. It is the
official group of the diffeomorphisms that are the identity near the curve.

## Main results

* `Published2.Links.CutAndCap.map_germStabilizer`
-/

open Set
open scoped Manifold ContDiff Topology

namespace Published2.Links.CutAndCap

/-- The germ stabiliser of a simple closed curve is the group of the orientation preserving
diffeomorphisms that are the identity near the curve, for each closed oriented surface and each
curve. -/
theorem map_germStabilizer {S : Canon.ClosedOrientedManifold 2}
    (γ : Canon.SimpleClosedCurve (𝓡 2) S.carrier) : γ.germStabilizer.map (Subgroup.subtype _) =
      diffeoGroupNear (Manifold.Orientation.otherEquiv.symm S.orientation) γ.range := by
  have h := fun f : S.carrier ≃ₜ S.carrier => MarkedMappingClassGroup.mem_markedDiffeoGroup_iff
    (Manifold.Orientation.otherEquiv.symm S.orientation) ∅ (f := f)
  ext f
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨((h f).2 f.2).1, eventually_nhdsSet_iff_forall.2 hf⟩
  · rintro ⟨hf, hA⟩
    exact ⟨⟨f, (h f).1 ⟨hf, image_empty _⟩⟩, eventually_nhdsSet_iff_forall.1 hA, rfl⟩

end Published2.Links.CutAndCap
