import Canon.Lemmas.Hyperbolic.FibreLift
import Canon.Lemmas.Topology.MappingTorus.Fibre

/-!
# The inclusion of the fibre of a mapping torus

The proofs on hyperbolic mapping tori include a surface in the mapping torus of a homeomorphism of
the surface, at height `0`.  The image of this inclusion is a fibre in the official sense, and the
homeomorphisms from mapping tori carry such images to all the fibres of a space.

## Main results

* `Published3.Links.FibreInclusion.isFibre_range_fibreInclusion`
* `Published3.Links.FibreInclusion.isFibre_iff_exists_fibreInclusion`
-/

universe u

namespace Published3.Links.FibreInclusion

/-- The image of the inclusion of a surface in a mapping torus, at height `0`, is a **fibre**. -/
theorem isFibre_range_fibreInclusion {S : Type*} [TopologicalSpace S] (φ : S ≃ₜ S) :
    MappingTorus.IsFibre (Set.range (Hyperbolic.fibreInclusion φ)) :=
  (MappingTorusB.isPresentation_mk φ).isFibre

/-- The **fibres** of a space are the images of the inclusions of the fibre in mapping tori that are
homeomorphic to the space. -/
theorem isFibre_iff_exists_fibreInclusion {M : Type u} [TopologicalSpace M] {F : Set M} :
    MappingTorus.IsFibre F ↔ ∃ (S : Type u) (_ : TopologicalSpace S) (φ : S ≃ₜ S)
      (e : MappingTorusB φ ≃ₜ M), Set.range (e ∘ Hyperbolic.fibreInclusion φ) = F := by
  constructor
  · rintro ⟨φ, e, he⟩
    exact ⟨F, inferInstance, φ, e, (congrArg Set.range (funext he)).trans Subtype.range_coe⟩
  · rintro ⟨S, _, φ, e, rfl⟩
    exact ((MappingTorusB.isPresentation_mk φ).homeomorph_comp e).isFibre

end Published3.Links.FibreInclusion
