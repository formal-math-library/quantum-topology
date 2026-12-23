import Canon.CobordismGeneral.Generation.Proofs.Models.Framing
import Canon.Geometry.Manifold.Instances.Grassmannian

/-!
# Spaces of framings in the proofs on cobordisms

The space `CobordismGeneral.Generation.FramingSpace k n` of
`Canon.CobordismGeneral.Generation.Proofs.Models.Framing` is the Stiefel manifold of the `k`-frames
of `ℝⁿ`.

## Main results

* `Published3.Links.FramingSpaceModels.framingSpace_agreement`
-/

namespace Published3.Links.FramingSpaceModels

/-- **The space of framings.** The lists of `k` independent vectors of `ℝⁿ`, with the topology of
the product, are the Stiefel manifold of the `k`-frames of `ℝⁿ`. -/
theorem framingSpace_agreement (k n : ℕ) :
    TopCat.of (CobordismGeneral.Generation.FramingSpace k n) =
      TopCat.of (StiefelManifold ℝ (Fin n → ℝ) k) :=
  rfl

end Published3.Links.FramingSpaceModels
