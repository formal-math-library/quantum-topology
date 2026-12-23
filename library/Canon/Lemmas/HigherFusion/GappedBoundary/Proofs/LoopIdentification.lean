/-
The category to which an identification of ΩFus with FSCat takes an endomorphism of the unit.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.FiniteImage
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Unique
import Canon.Lemmas.HigherFusion.GappedBoundary.SemisimpleEquivalence

/-!
# The identification of `ΩFus` with `FSCat`

An endomorphism `x` of the unit of `Fus` is a finite semisimple category. Every identification of
these endomorphisms with `FSCat` takes `x` to the same one, up to ℂ-linear equivalence: the category
of the 1-morphisms from the unit to `x`.

## Main results

* `HigherFusion.FullyFaithfulLoopMap.isEquivalentObj_obj_iff`: the category of an endomorphism.
* `HigherFusion.FullyFaithfulLoopMap.exists_linear_equivalence`: it does not depend on the
  identification.
-/

open CategoryTheory CategoryTheory.Limits Opposite HigherCat HigherCat.NUpleSimplicialSpace
open TensorCat Supplements FurtherProofs.TVRT

noncomputable section

namespace HigherFusion.FullyFaithfulLoopMap

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3} {E : FusEmbedding C}
  {T : (symmMonoidalFun (HigherBord.PBordFrGamma 3 3) E.model).Obj}

/-- An identification takes an endomorphism of the unit to a finite semisimple category equivalent
to that of the 1-morphisms from the unit. -/
private theorem exists_category (J : FullyFaithfulLoopMap T)
    {u : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj}
    (hu : IsUnitObj (truncationTarget emptyBordBase (liftedTheory T)) u)
    (x : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj) :
    ∃ A : CatCObj, (IsFiniteAbelian ℂ A ∧ IsSemisimple A) ∧ Nonempty (A.carrier ≌
      hoCat (((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).homSpace u x)) ∧
      IsEquivalentObj (J.target.obj (1 : ℕ)) (J.catC.obj A) (objMap (J.toCatC.app (1 : ℕ)) x) := by
  have hL := isCompleteNFoldSegal_truncationTarget (E.model_complete.2 (1 : ℕ)) T
  obtain ⟨y, v, hy, hv, h⟩ := exists_sameArrows T
  obtain ⟨k, ⟨e⟩⟩ := h.2 x
  obtain ⟨N, hN, ⟨e'⟩⟩ := (arrows_model E hv).1 k
  obtain ⟨F, _, -⟩ := exists_endsTransfer hL (isEquivalentObj_of_isUnitObj
    (isSymmetricMonoidal_truncationTarget E.model_complete.1 T) hL hu hy) (IsEquivalentObj.refl _ x)
  have hJ : ∀ a b, IsDwyerKanEquivalence (homSpaceMap (J.toCatC.app (1 : ℕ)) a b) :=
    FurtherProofs.CatC.fullyFaithful_comp J.toFSCat.2.2
      (isDwyerKanEquivalence_homSpaceMap_fsCatι J.catC) (J.catC.monoidal.1.1 (1 : ℕ))
  obtain ⟨A, G, _, _, _, hA⟩ := exists_label J.catC hJ hy N hN (e.symm.trans e')
  have : G.asEquivalence.functor.Additive := ‹G.Additive›
  have : G.asEquivalence.functor.Linear ℂ := ‹G.Linear ℂ›
  exact ⟨A, ⟨(isFiniteAbelian_congr ℂ G.asEquivalence).2 inferInstance,
    IsSemisimple.of_isEquivalence G.inv⟩,
    ⟨G.asEquivalence.trans ((e.symm.trans e').symm.trans F.asEquivalence.symm)⟩, hA⟩

/-- Categories that label equivalent objects are linearly equivalent. -/
private theorem exists_functor {K : SegalGamma ⥤ NUpleSimplicialSpace.{1} 2}
    (P : CatCPresentation K) {A B : CatCObj}
    (h : IsEquivalentObj (K.obj (1 : ℕ)) (P.obj A) (P.obj B)) :
    ∃ F : A.carrier ⥤ B.carrier, F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ := by
  obtain ⟨i⟩ := hoCat.nonempty_iso_of_isEquivalentObj h
  obtain ⟨U, -, hU⟩ := FurtherNotions.exists_isEquivalence_homMk_one P i
  exact ⟨U.functor, hU, inferInstance, inferInstance⟩

/-- **An identification of the endomorphisms of the unit of `Fus` with the finite semisimple
categories takes an endomorphism `x` to the category of the 1-morphisms from the unit to `x`.** -/
theorem isEquivalentObj_obj_iff (J : FullyFaithfulLoopMap T)
    {u x : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj}
    (hu : IsUnitObj (truncationTarget emptyBordBase (liftedTheory T)) u) (A : CatCObj) :
    IsEquivalentObj (J.target.obj (1 : ℕ)) (J.catC.obj A) (objMap (J.toCatC.app (1 : ℕ)) x) ↔
      IsFiniteAbelian ℂ A ∧ IsSemisimple A ∧ Nonempty (A.carrier ≌
        hoCat (((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).homSpace u x)) := by
  obtain ⟨B, ⟨_, _⟩, ⟨b⟩, hB⟩ := J.exists_category hu x
  have hK := J.catC.monoidal.2 (1 : ℕ)
  refine ⟨fun h => ?_, fun ⟨_, _, ⟨a⟩⟩ => ?_⟩
  · obtain ⟨F, _, _, _⟩ := exists_functor J.catC
      (isEquivalentObj_trans_of_isCompleteNFoldSegal hK h (isEquivalentObj_symm hB))
    have : F.asEquivalence.functor.Additive := ‹F.Additive›
    have : F.asEquivalence.functor.Linear ℂ := ‹F.Linear ℂ›
    exact ⟨(isFiniteAbelian_congr ℂ F.asEquivalence).2 inferInstance,
      IsSemisimple.of_isEquivalence F.inv, ⟨F.asEquivalence.trans b⟩⟩
  · have : HasFiniteBiproducts A.carrier := .of_hasFiniteCoproducts
    have : HasFiniteBiproducts B.carrier := .of_hasFiniteCoproducts
    obtain ⟨F, h₁, h₂, h₃⟩ := exists_linear_equivalence_of_equivalence ℂ (a.trans b.symm)
    exact isEquivalentObj_trans_of_isCompleteNFoldSegal hK
      (J.catC.isCatC.obj_equiv_iff.2 (nonempty_equivalence_catCObj h₁ h₂ h₃)) hB

/-- **Two identifications take an endomorphism of the unit to linearly equivalent categories.** -/
theorem exists_linear_equivalence (J J' : FullyFaithfulLoopMap T)
    {x : ((truncationTarget emptyBordBase (liftedTheory T)).obj (1 : ℕ)).Obj} {A A' : CatCObj}
    (h : IsEquivalentObj (J.target.obj (1 : ℕ)) (J.catC.obj A) (objMap (J.toCatC.app (1 : ℕ)) x))
    (h' : IsEquivalentObj (J'.target.obj (1 : ℕ)) (J'.catC.obj A')
      (objMap (J'.toCatC.app (1 : ℕ)) x)) :
    ∃ F : A.carrier ⥤ A'.carrier, F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ := by
  obtain ⟨u, -, hu, -⟩ := exists_sameArrows T
  obtain ⟨_, _, ⟨a⟩⟩ := (J.isEquivalentObj_obj_iff hu A).1 h
  obtain ⟨_, _, ⟨a'⟩⟩ := (J'.isEquivalentObj_obj_iff hu A').1 h'
  have : HasFiniteBiproducts A.carrier := .of_hasFiniteCoproducts
  have : HasFiniteBiproducts A'.carrier := .of_hasFiniteCoproducts
  exact exists_linear_equivalence_of_equivalence ℂ (a.trans a'.symm)

end HigherFusion.FullyFaithfulLoopMap

end
