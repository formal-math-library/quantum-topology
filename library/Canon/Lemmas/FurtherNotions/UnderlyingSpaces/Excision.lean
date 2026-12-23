import Canon.Lemmas.FurtherNotions.SpacesContinuity
import Canon.Lemmas.FurtherNotions.SpacesExcision
import Canon.Lemmas.FurtherNotions.UnderlyingSpaces.Functor

/-!
# The space of a manifold is a homology theory

The functor that sends a `B`-manifold to its space, with values in spaces under disjoint union, is
⊗-excisive: the space of a collar gluing is the homotopy pushout of the spaces of its two pieces
along that of the collar. It is continuous: an increasing union of open subspaces is their colimit.

## Main results

* `FurtherNotions.UnderlyingSpaces.isExcisive_ofMfld`
* `FurtherNotions.UnderlyingSpaces.isContinuous_ofMfld`
-/

open CategoryTheory MonoidalCategory Opposite Simplicial SimplicialCategory

noncomputable section

namespace FurtherNotions.UnderlyingSpaces

open Topology InfinityCat BManifold

variable (B : CategoryOfBasics) (P : ∀ (X : Type) [TopologicalSpace X], Prop := ⊤)

/-- **The functor that sends a manifold to its space satisfies ⊗-excision.** -/
theorem isExcisive_ofMfld [IsManifoldProperty P] :
    IsExcisive B (objectFamNerve.proj Kan.{0}) (ofMfld B P) :=
  SpacesExcision.isExcisive (Ψ := singleSpace) (isSymMonFunctor_ofMfld B P)
    nerveMap_single_comp_ofTensorNerve isInvertibleEdge_singleSpace isColimitCocone_singleSpace

/-- **The functor that sends a manifold to its space is continuous.** -/
theorem isContinuous_ofMfld :
    IsContinuous B (objectFamNerve.proj Kan.{0}) (ofMfld B P) := by
  refine SpacesContinuity.isContinuous (Ψ := singleSpace) nerveMap_single_comp_ofTensorNerve
    fun c hι hX => ?_
  have h := (isUnion_singularKan c hι hX).isColimitCocone.comp_iso
    (objectFamNerve.underlyingIso Kan.{0})
  exact (congrArg (fun k => IsColimitCocone ((k ≫ CoherentNerve.ofNerve Kan.{0}) ≫
    (objectFamNerve.underlyingIso Kan.{0}).hom) _) (nerveCocone_comp_nerveMap _ singularKan)).mpr h

end FurtherNotions.UnderlyingSpaces

end
