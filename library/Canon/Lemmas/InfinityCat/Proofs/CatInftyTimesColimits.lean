import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.InfinityCat.ClassifyingFibration.Proofs
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Compatible.Fold
import Canon.Lemmas.InfinityCat.CatInftyProduct
import Canon.Lemmas.InfinityCat.CoherentVertices
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.FurtherNotions.ObjectFamilies.Cartesian

/-!
# The product of infinity-categories is compatible with colimits

The infinity-category of infinity-categories has small colimits, and the product with a fixed
infinity-category has a right adjoint, so it preserves them.

## Main results

* `InfinityCat.hasColimitsOfShape_catInfty`
* `InfinityCat.CatInftyTimes.isAssociatedFunctor_product`: the tensor product is the product.
* `InfinityCat.CatInftyTimes.isCompatibleWithColimitsOfShape_proj`
* `InfinityCat.CatInftyTimes.isCompatibleWithColimitsOfShape_nDelta_proj`
-/

universe u

open CategoryTheory SSet Simplicial Opposite SimplicialCategory MonoidalCategory

noncomputable section

namespace InfinityCat

/-- The infinity-category of infinity-categories has small colimits. -/
theorem hasColimitsOfShape_catInfty {K : SSet.{u + 1}} (hK : ∀ n, Small.{u} (K.obj n)) :
    HasColimitsOfShape K CatInfty.{u} := by
  let e : K ≅ SSet.uliftFunctor.{u + 1, u}.obj (FunctorToTypes.shrink.{u} K) :=
    NatIso.ofComponents (fun n => ((equivShrink.{u} (K.obj n)).trans Equiv.ulift.symm).toIso)
      fun {m n} f => by
        ext x
        exact congrArg (fun y => ULift.up (equivShrink _ (K.map f y)))
          ((equivShrink.{u} (K.obj m)).symm_apply_apply x).symm
  have : Quasicategory CatInfty.{u} := inferInstanceAs (Quasicategory (SimplicialNerve CatObj.{u}))
  refine hasColimitsOfShape_of_iso_shape e fun p => ?_
  obtain ⟨c⟩ := (catInfty_limits_and_colimits_proved.{u, u}.1 _ p).2.1
  exact ⟨coconeCylinder c.1, coconeApex c.1, ι₀_coconeCylinder _, isColimitCocone_of_sset c.2⟩

namespace CatInftyTimes

open CoherentNerve FurtherNotions CatFamily

/-- The product of the members of a pair. -/
def ofFold (X : ObjectTuple 2 CatObj.{u}) (j : Fin 1) :
    (CartesianTuples.famObj X).inputs (FinPtd.fold.{u + 1} 2) j ⟶
      (CatProduct.tensor (X.mem 0) (X.mem 1)).carrier :=
  let p (i : Fin 2) := piSSetProj (X := fun i : {i : Fin 2 // FinPtd.fold.{u + 1} 2 i = some j} =>
    (X.mem i.1).carrier) ⟨i, congrArg some (Subsingleton.elim _ _)⟩
  CartesianMonoidalCategory.lift (p 0) (p 1)

/-- It is the product of the two infinity-categories. -/
theorem isIso_ofFold (X : ObjectTuple 2 CatObj.{u}) (j : Fin 1) : IsIso (ofFold X j) := by
  refine ⟨piSSetLift fun i => match i with
    | ⟨0, _⟩ => CartesianMonoidalCategory.fst _ _
    | ⟨1, _⟩ => CartesianMonoidalCategory.snd _ _, piSSet_hom_ext fun i => ?_, ?_⟩
  · obtain ⟨i, hi⟩ := i
    fin_cases i <;> rfl
  · ext d ⟨x, y⟩
    rfl

/-- A pair of infinity-categories goes to its product. -/
def foldHom (X : ObjectTuple 2 CatObj.{u}) : (CartesianTuples.fam 2).obj X ⟶
    (CartesianTuples.fam 1).obj ((CatProduct.product.comp SSet.{u} ObjectTuple.ofObject).obj X) :=
  CatFamily.homMk _ _ (FinPtd.fold.{u + 1} 2) (ofFold X)

/-- The map from a pair to its product is natural. -/
theorem isNatural_foldHom : IsNatural (F₀ := CartesianTuples.fam.{u} 2)
    (F₁ := (CatProduct.product.comp SSet.{u} ObjectTuple.ofObject).comp SSet.{u}
      (CartesianTuples.fam 1)) foldHom :=
  fun _ _ _ _ => CatFamily.mapObj_ext rfl fun _ _ _ _ => rfl

/-- The families of `m` infinity-categories are the fibre over `⟨m⟩`. -/
abbrev ofTuples (m : ℕ) : SimplicialNerve (ObjectTuple m CatObj.{u}) ⟶
    (fibre proj.{u} (NFin.pt m) : SSet.{u + 1}) :=
  CartesianTuples.tupled.toFibre isConstantOnEdges_indexFunctor m

instance (m : ℕ) : IsIso (ofTuples.{u} m) :=
  CartesianTuples.tupled.isIso_toFibre isConstantOnEdges_indexFunctor m

/-- The underlying infinity-category is that of infinity-categories. -/
def underlyingIso : SimplicialNerve CatObj.{u} ≅ (underlying proj.{u} : SSet.{u + 1}) :=
  CartesianTuples.tupled.underlyingIso isConstantOnEdges_indexFunctor

/-- **The tensor product of infinity-categories is their product**: this is the functor associated
to the fold map. -/
theorem isAssociatedFunctor_product : IsAssociatedFunctor proj.{u} (NFin.fold 2)
    (inv (ofTuples 2) ≫ mapOfEnriched (CatProduct.product.comp SSet.{u} ObjectTuple.ofObject) ≫
      ofTuples 1) :=
  CartesianTuples.tupled.isAssociatedFunctor isConstantOnEdges_indexFunctor
    foldHom isNatural_foldHom (f := FinPtd.fold.{u + 1} 2)
    (fun _ => funext fun _ => rfl) (fun X =>
      CartesianTuples.isStrictlyCoCartesian_homMk _ _ (isIso_ofFold X)) (e := NFin.fold 2) rfl

/-- **Infinity-categories with their products are compatible with small colimits.** -/
theorem isCompatibleWithColimitsOfShape_proj {K : SSet.{u + 1}} (hK : ∀ m, Small.{u} (K.obj m)) :
    IsCompatibleWithColimitsOfShape K (𝟙 NFin.{u + 1}) proj.{u} := by
  refine ComparisonTheorems.TCPresentation.isCompatibleWithColimitsOfShape_of_fold
    CartesianTuples.isSymmetricMonoidal_proj
    ((hasColimitsOfShape_catInfty hK).of_iso underlyingIso) fun y => ?_
  obtain ⟨v, rfl⟩ : ∃ v, underlyingIso.hom.app _ v = y :=
    ((isIso_iff_bijective (underlyingIso.{u}.hom.app _)).1 inferInstance).2 y
  obtain ⟨A, rfl⟩ := exists_eq_vertexOf v
  have key {T : EnrichedFunctor SSet.{u} (ObjectTuple 2 CatObj.{u}) (ObjectTuple 1 CatObj.{u})}
      {E : EnrichedFunctor SSet.{u} CatObj.{u} CatObj.{u}}
      (h : mapOfEnriched (CatProduct.pairWith A) ≫ mapOfEnriched T =
        mapOfEnriched E ≫ mapOfEnriched ObjectTuple.ofObject) :
      (underlyingIso.inv ≫ mapOfEnriched (CatProduct.pairWith A) ≫ ofTuples 2) ≫
        inv (ofTuples 2) ≫ mapOfEnriched T ≫ ofTuples 1 =
          underlyingIso.inv ≫ mapOfEnriched E ≫ underlyingIso.hom := by
    rw [Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, reassoc_of% h]
    rfl
  refine ⟨underlyingIso.inv ≫ mapOfEnriched (CatProduct.pairWith A) ≫ ofTuples 2, _, fun i => _,
    isAssociatedFunctor_product, fun i => CartesianTuples.tupled.isAssociatedFunctor _
      (CartesianTuples.tupled.eval i) (CartesianTuples.tupled.isNatural_eval i)
        (CartesianTuples.tupled.map_eval i) (CartesianTuples.tupled.isStrictlyCoCartesian_eval i)
          rfl, ?_, ?_, ?_⟩
  · refine (congrArg (AreNaturallyEquivalent · (𝟙 _)) ((key (T := ObjectTuple.eval 0)
      (E := EnrichedFunctor.id SSet.{u} CatObj.{u}) ?_).trans ?_)).mpr
        (areNaturallyEquivalent_refl _)
    · ext d S
      exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl
    · rw [CoherentNerve.mapOfEnriched_id, Category.id_comp, Iso.inv_hom_id]
  · refine (congrArg (AreNaturallyEquivalent · (SSet.const _)) ((key (T := ObjectTuple.eval 1)
      (E := CatProduct.constant A) ?_).trans ?_)).mpr (areNaturallyEquivalent_refl _)
    · ext d S
      exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl
    · rw [CatProduct.mapOfEnriched_constant, SSet.const_comp, SSet.comp_const]
  · refine (congrArg (PreservesColimitsOfShape K)
      (key (T := CatProduct.product.comp SSet.{u} ObjectTuple.ofObject)
        (E := CatProduct.tensorRight A) ?_)).mpr ?_
    · ext d S
      exact enrichedFunctor_ext_of_sigma fun _ _ _ _ => rfl
    · exact PreservesColimitsOfShape.iso_comp_iso underlyingIso.symm underlyingIso
        fun h x hh => CatProduct.isColimitCocone_tensorRight A hh

/-- **Infinity-categories with their products are compatible with geometric realizations.** -/
theorem isCompatibleWithColimitsOfShape_nDelta_proj :
    IsCompatibleWithColimitsOfShape (NDelta.{u + 1} 1) (𝟙 NFin.{u + 1}) proj.{u} :=
  isCompatibleWithColimitsOfShape_proj fun m =>
    have : Small.{u} (ComposableArrows (Fin 1 → SimplexCategory)ᵒᵖ m.unop.len) :=
      Small.mk' Equiv.ulift.{u}.symm
    have : Small.{u} ((SSet.uliftFunctor.{u + 1}.obj (SSet.uliftFunctor.{u, 0}.obj
        (nerve (Fin 1 → SimplexCategory)ᵒᵖ))).obj m) :=
      small_map (Equiv.ulift.trans Equiv.ulift)
    small_map ((nDeltaUliftIso.{u} 1).app m).toEquiv.symm

end CatInftyTimes

end InfinityCat

end
