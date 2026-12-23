/-
Mapping cylinders of disjoint unions of diffeomorphisms in a graph functor.
-/
import Canon.Lemmas.FurtherTheory.GraphFunctorRestriction
import Canon.Lemmas.FurtherTheory.RTMappingClasses

/-!
# Mapping cylinders of disjoint unions

In a symmetric monoidal functor on decorated cobordisms the mapping cylinder of the disjoint union
of two diffeomorphisms acts as the tensor product of the maps of their mapping cylinders.

## Main results

* `FurtherTheory.RTMappingClasses.tensor_map_comp`.
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory DGGPR
open FurtherTheory.GraphRestriction

noncomputable section

universe w v u

namespace FurtherTheory.RTMappingClasses

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  {S S' T T' : DecoratedSurface C}

/-- The mapping cylinder of a disjoint union of diffeomorphisms acts as the tensor product of the
maps of their cylinders. -/
theorem tensor_map_comp (hZ : IsGraphFunctor obj map μ ε) (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (hT : T.marks = ∅) (hT' : T'.marks = ∅)
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S'.surface.carrier}
    {g : T.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T'.surface.carrier}
    (hf : S.surface.orientation.Preserves S'.surface.orientation f)
    (hg : T.surface.orientation.Preserves T'.surface.orientation g)
    {A : DecoratedCobordism S S'} {B : DecoratedCobordism T T'}
    {Y : DecoratedCobordism (S.sum T) (S'.sum T')}
    (hA : A.IsMappingCylinder f) (hB : B.IsMappingCylinder g)
    (hY : Y.IsMappingCylinder (ClosedOrientedManifold.sumCongr f g)) :
    (map A ⊗ₘ map B) ≫ (μ S' T').hom = (μ S T).hom ≫ map Y := by
  rw [map_eq hZ hA (isMappingCylinder_plain hS hS' f hf),
    map_eq hZ hB (isMappingCylinder_plain hT hT' g hg)]
  have h := isDisjointUnion_plain hS hS' hT hT'
    (⟨(BordismB.cylinder S'.surface).relabelIn f hf, 0⟩ :
      ExtendedBordismB S.toExtendedSurface S'.toExtendedSurface)
    (⟨(BordismB.cylinder T'.surface).relabelIn g hg, 0⟩ :
      ExtendedBordismB T.toExtendedSurface T'.toExtendedSurface)
  have hp := ClosedOrientedManifold.preserves_sumCongr hf hg
  have he : ((BordismB.cylinder S'.surface).relabelIn f hf |>.sum
      ((BordismB.cylinder T'.surface).relabelIn g hg)).Equiv
      ((BordismB.cylinder (S'.surface.sum T'.surface)).relabelIn
        (ClosedOrientedManifold.sumCongr f g) hp) := by
    refine Hom.mk_eq_mk_iff.1 ((Hom.mk_tensor_mk _ _).symm.trans ?_)
    rw [← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder f hf),
      ← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder g hg),
      ← Hom.mk_eq_mk (ofDiffeo_equiv_relabelIn_cylinder _ hp)]
    exact Hom.ofDiffeo_tensor_ofDiffeo f hf g hg
  have hST := marks_sum_eq_empty hS hT
  have hST' := marks_sum_eq_empty hS' hT'
  refine (hZ.μ_natural _ _ _ h).trans (congrArg _ ?_)
  exact (hZ.map_congr _ _ (isDiffeomorphic_plain hST hST' he 0)).trans
    (map_eq hZ hY (isMappingCylinder_plain hST hST' _ hp)).symm

end FurtherTheory.RTMappingClasses

end
