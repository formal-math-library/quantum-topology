/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HigherFusion.Condensation.Proofs.ClassifyingRetracts
import Canon.Lemmas.HigherFusion.Condensation.Proofs.CompleteSource
import Canon.Lemmas.InfinityCat.Proofs.SplitEquivalence
import Canon.Lemmas.InfinityCat.SegalRow.Proofs.Localization
import Canon.Lemmas.Supplements.IdempotentCompletion.Proofs.Invariance
import Canon.Lemmas.Supplements.PresentableMorita.Opposite
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PresheafMap

/-!
# Splitting of idempotents and opposites

If all idempotents of an infinity-category split, so do those of the opposite one: its idempotent
completion consists of retracts of its objects, and these are retracts in the opposite category too.

## Main results

* `InfinityCat.splitsIdempotents_segalRow_iff`: complete Segal spaces.
* `InfinityCat.exists_splitting_extension`: the idempotent completion.
* `InfinityCat.SplitsIdempotents.strictOpposite`
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open HigherFusion (CondensatesExhaust)
open Checks.FullyFaithfulSegal (objectOf objectOf_surjective objectOf_objMap)

namespace InfinityCat

section Completion

variable {X Y Z : InftyNCat.{u} 1}

/-- Full faithfulness and exhaustion by condensates do not change along equivalences of the
source. -/
theorem isFullyFaithful_condensatesExhaust_comp_iff (w : X ⟶ Y) (g : Y ⟶ Z)
    (hw : levelwiseWeakEquivalences 1 w) :
    HigherFusion.IsFullyFaithful (n := 0) (w ≫ g).hom ∧ CondensatesExhaust (w ≫ g).hom ↔
      HigherFusion.IsFullyFaithful (n := 0) g.hom ∧ CondensatesExhaust g.hom := by
  have hw' : ∀ K, HigherCat.IsWeakEquivalence (w.hom.app K) := fun K => hw K.unop
  refine ⟨fun h => ⟨HigherFusion.Condensation.isFullyFaithful_of_comp w.hom g.hom
    (isDwyerKanEquivalence_of_forall_isWeakEquivalence _ (fun K => X.property.2.1 K.unop)
      (fun K => Y.property.2.1 K.unop) hw') X.property.1 Y.property Z.property h.1,
    fun z => ?_⟩, fun h => HigherFusion.Condensation.isFullyFaithful_condensatesExhaust_comp w.hom
      g.hom X.property Y.property Z.property hw' h.1 h.2⟩
  obtain ⟨x, hx⟩ := h.2 z
  exact ⟨objMap w.hom x, hx⟩

/-- Full faithfulness and exhaustion by condensates do not change along equivalences of the
target. -/
theorem isFullyFaithful_condensatesExhaust_iff_comp (f : X ⟶ Y) (w : Y ⟶ Z)
    (hw : levelwiseWeakEquivalences 1 w) :
    HigherFusion.IsFullyFaithful (n := 0) f.hom ∧ CondensatesExhaust f.hom ↔
      HigherFusion.IsFullyFaithful (n := 0) (f ≫ w).hom ∧ CondensatesExhaust (f ≫ w).hom :=
  have hw' : ∀ K, HigherCat.IsWeakEquivalence (w.hom.app K) := fun K => hw K.unop
  and_congr (HigherFusion.Condensation.isFullyFaithful_comp_iff f.hom w.hom X.property.1
    Y.property.1 Z.property.1 hw') (HigherFusion.Condensation.condensatesExhaust_comp_iff f.hom
      w.hom Y.property Z.property hw')

/-- Idempotents split in a complete Segal space exactly if they do in its infinity-category. -/
theorem splitsIdempotents_segalRow_iff (K : InftyNCat.{u} 1) :
    SplitsIdempotents (segalRow.obj K) ↔ HigherFusion.IsCondensationComplete K.obj :=
  (HigherFusion.Condensation.isCondensationComplete_iff_of_levelwise (fromSegalRow.app K).hom
    (classifying.obj _).property (segalHull.obj K).property
      fun L => levelwiseWeakEquivalences_fromSegalRow K L.unop).trans
    (HigherFusion.Condensation.isCondensationComplete_iff_of_levelwise (toSegalHull.app K).hom
      K.property (segalHull.obj K).property
        fun L => levelwiseWeakEquivalences_toSegalHull K L.unop).symm

/-- **Idempotent completions.**  Every infinity-category is a full subcategory of one in which all
idempotents split and all objects are retracts of its objects. -/
theorem exists_splitting_extension (B : CatObj.{u}) : ∃ (D : CatObj.{u}) (F : B ⟶ D),
    SplitsIdempotents D ∧ HigherFusion.IsFullyFaithful (n := 0) (classifying.map F).hom ∧
      CondensatesExhaust (classifying.map F).hom := by
  obtain ⟨K, f, hf, ef, cK⟩ := HigherFusion.Condensation.exists_extension (n := 0)
    (classifying.obj B) fun _ _ => trivial
  have hr : levelwiseWeakEquivalences 1 (classifying.map (toSegalRow.app B)) := fun K =>
    (isEquivalence_iff_isWeakEquivalence_classifyingSegalSpace_map _).1
      (isEquivalence_toSegalRow B) (op K)
  refine ⟨segalRow.obj K, toSegalRow.app B ≫ segalRow.map f,
    (splitsIdempotents_segalRow_iff K).2 cK, ?_⟩
  have h := (isFullyFaithful_condensatesExhaust_iff_comp f (toSegalHull.app K)
    (levelwiseWeakEquivalences_toSegalHull K)).1 ⟨hf, ef⟩
  rw [show f ≫ toSegalHull.app K = toSegalHull.app _ ≫ segalHull.map f from
    toSegalHull.naturality f, isFullyFaithful_condensatesExhaust_comp_iff _ _
      (levelwiseWeakEquivalences_toSegalHull _)] at h
  rw [classifying.map_comp, isFullyFaithful_condensatesExhaust_comp_iff _ _ hr,
    isFullyFaithful_condensatesExhaust_iff_comp _ (fromSegalRow.app K)
      (levelwiseWeakEquivalences_fromSegalRow K),
    show classifying.map (segalRow.map f) ≫ fromSegalRow.app K =
      fromSegalRow.app _ ≫ segalHull.map f from fromSegalRow.naturality f,
    isFullyFaithful_condensatesExhaust_comp_iff _ _ (levelwiseWeakEquivalences_fromSegalRow _)]
  exact h

end Completion

/-- Exhaustion by condensates passes to opposites. -/
theorem condensatesExhaust_op {B D : SSet.{u}} [Quasicategory D] {F : B ⟶ D}
    (h : CondensatesExhaust (classifyingSegalSpace.map F)) :
    CondensatesExhaust (classifyingSegalSpace.map (opFunctor.map F)) := fun y => by
  obtain ⟨y', hy'⟩ := objectOf_surjective (opObjEquiv (objectOf y))
  obtain ⟨x', hx'⟩ := h y'
  obtain ⟨x, hx⟩ := objectOf_surjective (C := B.op) (opObjEquiv.symm (objectOf x'))
  obtain ⟨i, r, ⟨s⟩⟩ := HigherFusion.condenses_iff_exists_compStruct.1 hx'
  have : Quasicategory D.op := SSet.JoyalHorn.quasicategory_op
  have h₀ : objectOf (objMap (classifyingSegalSpace.map (opFunctor.map F)) x) =
      opObjEquiv.symm (objectOf (objMap (classifyingSegalSpace.map F) x')) := by
    rw [objectOf_objMap, objectOf_objMap, hx]
    rfl
  have h₁ : objectOf y = opObjEquiv.symm (objectOf y') := (Equiv.eq_symm_apply _).2 hy'.symm
  have t := nonempty_compStruct_opEdge s
  rw [opEdge_id] at t
  refine ⟨x, HigherFusion.condenses_iff_exists_compStruct.2 ?_⟩
  rw [h₀, h₁]
  exact ⟨opEdge r, opEdge i, t⟩

/-- The opposite of the opposite. -/
theorem CatObj.op_op (B : CatObj.{u}) : CatObj.op (CatObj.op B) = B :=
  ObjectProperty.FullSubcategory.ext (ComplementaryLemmas.op_op B.carrier)

/-- All idempotents split if they do in the opposite infinity-category. -/
theorem SplitsIdempotents.of_op {B : CatObj.{u}} (h : SplitsIdempotents (CatObj.op B)) :
    SplitsIdempotents B := by
  obtain ⟨D, F, hD, hF, eF⟩ := exists_splitting_extension B
  let G : CatObj.op B ⟶ CatObj.op D := CatObj.strictOpposite.map F
  have hG := HigherFusion.Condensation.isDwyerKanEquivalence_of_condensatesExhaust
    (classifying.map G) ((Checks.FullyFaithfulSegal.isFullyFaithful_classifyingSegalSpace_map_iff
      (C := B.carrier.op) (D := D.carrier.op) (opFunctor.map F)).2
        ((Checks.FullyFaithfulSegal.isFullyFaithful_classifyingSegalSpace_map_iff
          (C := B.carrier) (D := D.carrier) F).1 hF).op) (condensatesExhaust_op eF) h
    fun _ _ => trivial
  obtain ⟨hB', hD', H, h₁, h₂⟩ : IsEquivalence (show B.carrier.op ⟶ D.carrier.op from G) :=
    (isEquivalence_iff_isWeakEquivalence_classifyingSegalSpace_map _).2 fun K =>
      hG.isWeakEquivalence_app_of_isCompleteNFoldSegal (classifying.obj (CatObj.op B)).property
        (classifying.obj (CatObj.op D)).property K
  have hH : IsEquivalence H := ⟨hD', hB', _, h₂.symm, h₁.symm⟩
  have := SplitsIdempotents.of_isEquivalence (C := CatObj.op (CatObj.op D))
    (D := CatObj.op (CatObj.op B)) hH.op (by rwa [CatObj.op_op])
  rwa [CatObj.op_op] at this

/-- **Splitting of idempotents is self-dual.** -/
theorem SplitsIdempotents.strictOpposite {C : CatObj.{u}} (h : SplitsIdempotents C) :
    SplitsIdempotents (CatObj.strictOpposite.obj C) :=
  .of_op (B := CatObj.op C) (by rwa [CatObj.op_op])

end InfinityCat
