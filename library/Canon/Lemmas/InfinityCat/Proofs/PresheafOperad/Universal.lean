import Canon.Lemmas.InfinityCat.SectionsFunctor.MappingKan
import Canon.Lemmas.InfinityCat.BarExistence.Proofs.UniversalHomotopy
import Canon.Bridge.Proofs.InfinityCat.PrLDuality.Quasicategories
import Canon.Lemmas.InfinityCat.LinearFunctorSpace
import Canon.Lemmas.Supplements.PresentableMorita.FreeCocompletion
import Canon.Bridge.Proofs.InfinityCat.PathObjectLocalization.CoreEquivalence

/-!
# Free cocompletions are universal

The functors out of a free cocompletion that keep colimits are the functors out of the
infinity-category below.  So a free cocompletion is a universal arrow to the presentable
infinity-categories.

See more: Lurie, *Higher topos theory*, Theorem 5.1.5.6.

## Main result

* `InfinityCat.exists_isUniversalArrow_of_isFreeCocompletion`
-/

universe w u

open CategoryTheory SSet Simplicial SimplicialCategory MonoidalCategory Opposite

namespace InfinityCat

variable {C : CatObj.{u}} {D : PresentableObj.{w, u}}

/-- The mapping spaces of presentable infinity-categories are the cores of the functors that keep
colimits. -/
theorem PresentableObj.mappingSpace_eq (D S : PresentableObj.{w, u}) :
    PresentableObj.mappingSpace D S =
      core (sHom D.carrier S.carrier) ⊓ cocontinuousFunctors.{w} D.carrier S.carrier := by
  refine congrArg (core _ ⊓ ·) (congrArg (fullSubcomplex _) (Set.ext fun v => ?_))
  refine Iff.trans ?_ ((vertex_mem_fullSubcomplex_iff v).symm.trans
    (mem_cocontinuousFunctors_iff v)).symm
  exact iff_of_eq (congrArg SSet.PreservesSmallColimits.{w} rfl)

/-- Restriction along a free cocompletion is an equivalence on the mapping spaces to presentable
infinity-categories. -/
theorem isWeakEquivalence_precomp_of_isFreeCocompletion (j : C ⟶ PresentableObj.forget.obj D)
    (hj : Supplements.IsFreeCocompletion.{w} (show C.carrier ⟶ D.carrier from j))
    (S : PresentableObj.{w, u}) : HigherCat.IsWeakEquivalence
      (PresentableObj.forget.map D S ≫ CoherentNerve.sPrecomp j (PresentableObj.forget.obj S)) := by
  let L := cocontinuousFunctors.{w} D.carrier S.carrier
  let j' : C.carrier ⟶ D.carrier := j
  have h := isWeakEquivalence_coreMap_of_isEquivalence (hj S.carrier S.isPresentable.1)
  let i : (PresentableObj.mappingSpace D S : SSet.{u}) ≅ (core (L : SSet.{u}) : SSet.{u}) :=
    Subcomplex.eqToIso (PresentableObj.mappingSpace_eq D S) ≪≫ coreInfIso _
  have e : PresentableObj.forget.map D S ≫
      CoherentNerve.sPrecomp j (PresentableObj.forget.obj S) = i.hom ≫
        coreMap (L.ι ≫ (MonoidalClosed.pre j').app S.carrier) := by
    refine (cancel_mono (core (sHom C.carrier S.carrier)).ι).1 ?_
    ext d s
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (FoundationalLemmas.SigmaInfinity.sPrecomp_eq_pre j' _) d) s.1)
  rw [e]
  exact (HigherCat.isWeakEquivalence_of_isIso i.hom).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 h)

/-- **A free cocompletion is a universal arrow** to presentable infinity-categories. -/
theorem exists_isUniversalArrow_of_isFreeCocompletion (j : C ⟶ PresentableObj.forget.obj D)
    (hj : Supplements.IsFreeCocompletion.{w} (show C.carrier ⟶ D.carrier from j)) :
    ∃ η : Edge (CoherentNerve.vertexOf C)
        (PrL.inclusion.{w, u}.app _ (CoherentNerve.vertexOf D)),
      η.edge = (CoherentNerve.nerveEdge j).edge ∧ IsUniversalArrow PrL.inclusion.{w, u} η := by
  have : ∀ X Y : CatObj.{u}, KanComplex (sHom X Y) := Straightening.kanComplex_mappingSpace
  obtain ⟨η, hη, h⟩ := exists_isUniversalArrow_of_universal PresentableObj.forget.{w, u} rfl j
    (isWeakEquivalence_precomp_of_isFreeCocompletion j hj)
  exact ⟨η, hη.trans (FurtherNotions.YonedaRigid.precomposedEdge_eq j), h⟩

end InfinityCat
