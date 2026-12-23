import Canon.Bridge.Proofs.Export.Higher.MatchingWeighted
import Canon.Export.Higher.ReedyFibrant

/-!
# Reedy fibrant simplicial spaces: the proofs' version and the official one

The proofs ask that restriction along every inclusion of simplicial sets, read as discrete
simplicial spaces, is a Kan fibration between the spaces of maps into the given simplicial space.
The official version asks that the matching maps, from each level to its limit weighted by the
boundary of the simplex, are Kan fibrations. The two conditions hold for the same simplicial spaces.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra

namespace Published2.Links.SegalSpace

/-- Restriction of spaces of maps from a simplex to its boundary, both read as discrete simplicial
spaces, is isomorphic to the map of limits weighted by the simplex and by its boundary. -/
theorem nonempty_arrowIso_weightedLim (X : SimplicialObject SSet.{u}) (a : ℕ) :
    Nonempty (Arrow.mk (Canon.mapSpace.precomp
        (Canon.discreteSpaceMap (∂Δ[a] : SSet.Subcomplex (Δ[a] : SSet.{u})).ι) X) ≅
      Arrow.mk (Functor.weightedLimFlipObjMap
        (∂Δ[a] : SSet.Subcomplex (Δ[a] : SSet.{0})).ι X)) := by
  let E (j : SimplexCategoryᵒᵖ) : (Δ[a] : SSet.{0}).obj j ≃ (Δ[a] : SSet.{u}).obj j :=
    SSet.stdSimplex.objEquiv.trans SSet.stdSimplex.objEquiv.symm
  let H := Export.MatchingWeighted.isLimit (X := X) E (fun _ _ _ _ => rfl)
  let H' := Functor.isLimitWeightedLimCone (Δ[a] : SSet.{0}) X
  let G := Export.MatchingWeighted.isLimit (X := X)
    (Export.MatchingWeighted.boundaryEquiv.{u} a) (fun _ _ _ _ => rfl)
  let G' := Functor.isLimitWeightedLimCone (∂Δ[a] : SSet.{0}) X
  refine ⟨Arrow.isoMk (H.conePointUniqueUpToIso H') (G.conePointUniqueUpToIso G') ?_⟩
  refine Functor.weightedLimObjObj.hom_ext fun {j} σ => ?_
  have h₁ : (H.conePointUniqueUpToIso H').hom ≫ Functor.weightedLimObjObjπ _ X σ.1 =
      Export.MatchingWeighted.evalAt X (E j σ.1) :=
    IsLimit.conePointUniqueUpToIso_hom_comp H H' (Functor.elementsMk _ _ σ.1)
  have h₂ : (G.conePointUniqueUpToIso G').hom ≫ Functor.weightedLimObjObjπ _ X σ =
      Export.MatchingWeighted.evalAt X (Export.MatchingWeighted.boundaryEquiv.{u} a j σ) :=
    IsLimit.conePointUniqueUpToIso_hom_comp G G' (Functor.elementsMk _ _ σ)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (Functor.weightedLimObjObjMap_π _ X σ)).trans (h₁.trans ?_))
  refine Eq.trans ?_ ((congrArg (_ ≫ ·) h₂).symm.trans (Category.assoc _ _ _).symm)
  rfl

open SSet.modelCategoryQuillen in
/-- A simplicial space is discretely fibrant in the sense of the proofs exactly if it is Reedy
fibrant in the official sense. -/
theorem isDiscretelyFibrant_iff (X : SimplicialObject SSet.{u}) :
    Canon.SimplicialSpace.IsDiscretelyFibrant X ↔ Export.IsReedyFibrant X := by
  have e := fun a => Classical.choice (nonempty_arrowIso_weightedLim X a)
  constructor
  · intro h A B i hi
    obtain ⟨a⟩ := hi
    exact ⟨inferInstance, inferInstance, (J.rlp.arrow_mk_iso_iff (e a)).1
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (h _ inferInstance))⟩
  · intro h
    refine Canon.SimplicialSpace.isDiscretelyFibrant_of_boundary fun a => ?_
    obtain ⟨_, _, hm⟩ := h _ (MorphismProperty.ofHoms.mk a)
    exact (SSet.modelCategoryQuillen.fibration_iff _).2 ((J.rlp.arrow_mk_iso_iff (e a)).2 hm)

/-- In every model structure on simplicial sets whose fibrations are the Kan fibrations, the Reedy
fibrant simplicial objects are the simplicial spaces that are discretely fibrant in the sense of the
proofs. -/
theorem isDiscretelyFibrant_iff_isReedyFibrant [ModelCategory SSet.{u}]
    (h : fibrations SSet.{u} = SSet.modelCategoryQuillen.J.{u}.rlp)
    (X : SimplicialObject SSet.{u}) :
    Canon.SimplicialSpace.IsDiscretelyFibrant X ↔ X.IsReedyFibrant := by
  rw [isDiscretelyFibrant_iff, SimplicialObject.IsReedyFibrant, h]
  exact Iff.rfl

end Published2.Links.SegalSpace
