import Canon.Bridge.Proofs.Hyperbolic.KnotClasses
import Canon.StandardForms.KnotEncodings.Proofs.Encodings

/-!
# Hyperbolic knots

`Canon.IsHyperbolicKnot` is a property of tame subsets of the `3`-sphere, the official
`Knot.Link.IsHyperbolic` one of smooth knots. They agree for the image of every smooth knot, and
every hyperbolic subset is ambient isotopic to such an image.

## Main results

* `Published2.Links.Hyperbolic.isHyperbolicKnot_carrier_iff`
* `Published2.Links.Hyperbolic.isHyperbolicKnot_iff_exists`
-/

open Metric StandardForms.KnotEncodings
open scoped Manifold

namespace Published2.Links.Hyperbolic

/-- The image of a smooth knot of the `3`-sphere is hyperbolic in the sense of
`Canon.IsHyperbolicKnot` exactly when the knot is hyperbolic in the official sense. -/
theorem isHyperbolicKnot_carrier_iff
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} :
    Canon.IsHyperbolicKnot L.carrier ↔ L.IsHyperbolic :=
  ⟨fun h => Knot.Link.isHyperbolic_iff_exists_hasHyperbolicVolume.2 h.2,
    fun h => ⟨L.isSmoothKnot_carrier.isTameKnot, h.exists_hasHyperbolicVolume⟩⟩

/-- Homeomorphisms of the `3`-sphere preserve the hyperbolic knots in the sense of
`Canon.IsHyperbolicKnot`. -/
theorem isHyperbolicKnot_image {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hK : Canon.IsHyperbolicKnot K)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Canon.IsHyperbolicKnot (g '' K) :=
  ⟨hK.1.image g.isOpenEmbedding, hK.2.imp fun _ hv =>
    hv.congr ((g.image Kᶜ).trans (.setCongr (Set.image_compl_eq g.bijective)))⟩

/-- A subset of the `3`-sphere is hyperbolic in the sense of `Canon.IsHyperbolicKnot` exactly when
it is ambient isotopic to the image of a smooth knot that is hyperbolic in the official sense. -/
theorem isHyperbolicKnot_iff_exists {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    Canon.IsHyperbolicKnot K ↔
      ∃ L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
        Knot.AmbientIsotopic K L.carrier ∧ L.IsHyperbolic := by
  constructor
  · intro hK
    obtain ⟨L, hL⟩ := exists_orientationPreservingEquivalent_carrier
      (Knot.isTame_iff_isTameKnot.2 hK.1)
    refine ⟨L, ambientIsotopic_of_orientationPreservingEquivalent hL,
      isHyperbolicKnot_carrier_iff.1 ?_⟩
    obtain ⟨g, -, hg⟩ := hL
    exact hg ▸ isHyperbolicKnot_image hK g
  · rintro ⟨L, ⟨φ, -, -, hφ⟩, h⟩
    have := isHyperbolicKnot_image (isHyperbolicKnot_carrier_iff.2 h) (φ 1).symm
    rwa [← hφ, Homeomorph.image_symm, Homeomorph.preimage_image] at this

end Published2.Links.Hyperbolic
