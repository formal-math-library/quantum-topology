import Canon.Bridge.Proofs.Export.Higher.ReedyFibrant
import Canon.Export.Higher.SegalAlong
import Canon.Lemmas.HigherCat.DiscreteWeightedLimit
import Canon.Lemmas.Links3.Proofs.HigherCat.SegalSpace
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Family

/-!
# The Segal condition in one direction

An n-uple simplicial space is a Segal space in one direction when each of its slices is a Segal
space in the sense of Rezk.  Fibrancy of the slices is written as a condition on spaces of maps out
of discrete simplicial spaces, or as a condition on the matching maps.

## Main results

* `Published3.Links.SegalAlong.isDiscretelyFibrant_iff`: the two forms of fibrancy agree.
* `Published3.Links.SegalAlong.isSegalAlong_iff`: the two forms of the Segal condition agree.
-/

universe u

open CategoryTheory Limits Simplicial Opposite HomotopicalAlgebra SSet.modelCategoryQuillen

namespace Published3.Links.SegalAlong

/-- Restriction of maps out of a discrete simplex to its boundary is the matching map. -/
theorem nonempty_arrowIso (X : SimplicialObject SSet.{u}) (a : ℕ)
    [HasWeightedLimit (∂Δ[a] : SSet.{0}) X] :
    Nonempty (Arrow.mk (Canon.mapSpace.precomp
      (Canon.discreteSpaceMap (∂Δ[a] : SSet.Subcomplex.{u} Δ[a]).ι) X) ≅
        Arrow.mk (SSet.DiscreteBisimplicial.stdSimplexRestriction X
          (∂Δ[a] : SSet.Subcomplex.{0} Δ[a]).ι)) := by
  let H := Export.ReedyFibrant.isLimit (X := X) (Export.ReedyFibrant.boundaryEquiv.{u} a)
    (fun _ _ _ _ => rfl)
  let H' := Functor.isLimitWeightedLimCone (∂Δ[a] : SSet.{0}) X
  refine ⟨Arrow.isoMk (Canon.SimplicialSpace.evalStd ⦋a⦌ X) (H.conePointUniqueUpToIso H') ?_⟩
  refine Functor.weightedLimObjObj.hom_ext fun {j} σ => ?_
  refine (Category.assoc _ _ _).trans
    ((congrArg _ (Functor.isLimitWeightedLimCone_fac _ X _ _ σ)).trans ?_)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine Eq.trans ?_ (congrArg _
    (IsLimit.conePointUniqueUpToIso_hom_comp H H' (Functor.elementsMk _ _ σ)).symm)
  apply SSet.hom_ext
  intro l
  ext α
  have h := Canon.SimplicialSpace.evalStd_naturality (SSet.stdSimplex.objEquiv σ.val) X
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h l) α).symm.trans ?_
  exact congrArg (fun t => (α.app j).app l (t, Canon.mapSpace.idSimplex l))
    (SSet.stdSimplex.objEquiv.injective (Category.id_comp (SSet.stdSimplex.objEquiv σ.val)))

/-- **The two forms of fibrancy agree**: restriction of maps out of discrete simplicial spaces along
every monomorphism is a Kan fibration exactly when the matching maps are Kan fibrations. -/
theorem isDiscretelyFibrant_iff (X : SimplicialObject SSet.{u}) :
    Canon.SimplicialSpace.IsDiscretelyFibrant X ↔ Export.IsReedyFibrant X := by
  have h : ∀ a : ℕ, Fibration (Canon.mapSpace.precomp
      (Canon.discreteSpaceMap (∂Δ[a] : SSet.Subcomplex.{u} Δ[a]).ι) X) ↔
        J.{u}.rlp (Functor.weightedLimFlipObjMap (∂Δ[a] : SSet.Subcomplex.{0} Δ[a]).ι X) :=
    fun a => (fibration_iff _).trans
      ((J.rlp.arrow_mk_iso_iff (nonempty_arrowIso X a).some).trans
        (SSet.DiscreteBisimplicial.weightedLimFlipObjMap_stdSimplex_iff X J.rlp _).symm)
  constructor
  · rintro hX A B i ⟨a⟩
    exact ⟨inferInstance, inferInstance, (h a).1 (hX _ inferInstance)⟩
  · intro hX
    refine Canon.SimplicialSpace.isDiscretelyFibrant_of_boundary fun a => (h a).2 ?_
    obtain ⟨_, _, hf⟩ := hX _ (boundary_ι_mem_I.{0} a)
    exact hf

/-- **The Segal condition in one direction has two equivalent forms.** -/
theorem isSegalAlong_iff {n : ℕ} (i : Fin n) (X : HigherCat.NUpleSimplicialSpace.{u} n) :
    Canon.MultiSimplicialSpace.IsSegalAlong i X ↔ Export.IsSegalAlong {i} X := by
  constructor
  · rintro ⟨hF, hS⟩ _ rfl k
    exact ⟨(isDiscretelyFibrant_iff _).1 (hF k), (SegalSpace.isSegalSpace_iff _).1 (hS k)⟩
  · intro h
    exact ⟨fun k => (isDiscretelyFibrant_iff _).2 (h i rfl k).1,
      fun k => (SegalSpace.isSegalSpace_iff _).2 (h i rfl k).2⟩

end Published3.Links.SegalAlong
