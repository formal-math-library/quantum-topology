import Canon.Lemmas.AdditionalLemmas.Completion.Witnesses.Rows
import Canon.Lemmas.Checks.InfinityCat.Proofs.ClassifyingEquivalence
import Canon.Lemmas.InfinityCat.SegalRow.Basic

/-!
# A complete Segal space is the classifying diagram of its infinity-category

The maps from a complete Segal space and from the classifying diagram of its infinity-category to
the third complete Segal space are levelwise weak equivalences.

## Main results

* `InfinityCat.levelwiseWeakEquivalences_toSegalHull`,
  `InfinityCat.levelwiseWeakEquivalences_fromSegalRow`: the two maps.
* `InfinityCat.isEquivalence_firstRowMap_iff`, `InfinityCat.isEquivalence_segalRow_map_iff`: the
  weak equivalences are the maps that become equivalences of infinity-categories.
* `InfinityCat.isWeakEquivalence_toCoreDiagonal_app_app`: the first map, for all complete Segal
  spaces with fibrant restrictions.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherFusion AdditionalLemmas AdditionalLemmas.SegalCompletion

namespace InfinityCat

/-- A complete Segal space with fibrant restrictions is equivalent to the diagonals of the spaces of
simplices of its rows. -/
theorem isWeakEquivalence_toCoreDiagonal_app_app {Y : SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    (hY : HasFibrantRestrictions Y) (hS : IsCompleteSegalSpace Y) (k : SimplexCategoryᵒᵖ) :
    HigherCat.IsWeakEquivalence ((toCoreDiagonal.app Y).app k) := by
  have hr := isWeakEquivalence_replacementUnit_app_app (coreDiagonal.obj Y)
  obtain ⟨h₁, h₂⟩ := isCompleteSegalSpace_replacement_coreDiagonal hY hS.1
  refine (hr k).of_comp_right ?_
  induction k using Opposite.rec with | _ k
  induction k using SimplexCategory.rec with | _ m
  refine ((Completion.isFullyFaithful_iff_forall_mapSpace (hS.1.1 0) (hS.1.1 1) (h₁.1.1 0)
    (h₁.1.1 1)).2 h₂).isWeakEquivalence_app hS h₁ (fun p => ?_) m
  obtain ⟨q, rfl⟩ := (hr (op ⦋0⦌)).bijective_mapπ₀.2 p
  obtain ⟨d, rfl⟩ := SSet.π₀.mk_surjective q
  have := isIso_firstRowMap_toCoreDiagonal Y
  obtain ⟨y, rfl⟩ := ((isIso_iff_bijective ((firstRowMap (toCoreDiagonal.app Y)).app
    (op ⦋0⦌))).1 inferInstance).2 d
  exact ⟨SSet.π₀.mk y, SSet.mapπ₀_comp_apply _ _ _⟩

/-- A complete Segal space maps to the third one by a levelwise weak equivalence. -/
theorem levelwiseWeakEquivalences_toSegalHull (X : InftyNCat.{u} 1) :
    levelwiseWeakEquivalences 1 (toSegalHull.app X) := fun K =>
  have hY := isCompleteSegalSpace_simplicialRow X.property
  (isWeakEquivalence_of_isIso (X.obj.map (singleIndexIso.hom.app K).op)).comp
    ((isWeakEquivalence_replacementUnit_app_app _ _).comp
      ((isWeakEquivalence_toCoreDiagonal_app_app (hasFibrantRestrictions_replacement _)
        (isCompleteSegalSpace_replacement hY) _).comp
          (isWeakEquivalence_replacementUnit_app_app _ _)))

/-- The classifying diagram of its infinity-category maps to the third one by a levelwise weak
equivalence. -/
theorem levelwiseWeakEquivalences_fromSegalRow (X : InftyNCat.{u} 1) :
    levelwiseWeakEquivalences 1 (fromSegalRow.app X) := fun _ =>
  (isWeakEquivalence_fromClassifyingDiagram_app (hasFibrantRestrictions_replacement _)
    (isCompleteSegalSpace_replacement (isCompleteSegalSpace_simplicialRow X.property)).1 _).comp
      (isWeakEquivalence_replacementUnit_app_app _ _)

/-- In a square with weak equivalences as horizontal sides, one vertical side is a weak equivalence
when the other one is. -/
theorem isWeakEquivalence_iff_of_square {A B A' B' : SSet.{u}} {f : A ⟶ B} {g : A' ⟶ B'}
    {a : A ⟶ A'} {b : B ⟶ B'} (h : f ≫ b = a ≫ g) (ha : HigherCat.IsWeakEquivalence a)
    (hb : HigherCat.IsWeakEquivalence b) :
    HigherCat.IsWeakEquivalence f ↔ HigherCat.IsWeakEquivalence g :=
  ⟨fun hf => ha.of_comp_left (h ▸ hf.comp hb), fun hg => hb.of_comp_right (h ▸ ha.comp hg)⟩

/-- A map of complete Segal spaces with fibrant restrictions is an equivalence of first rows exactly
when it is a levelwise weak equivalence. -/
theorem isEquivalence_firstRowMap_iff {Y Z : SimplexCategoryᵒᵖ ⥤ SSet.{u}}
    (hY : HasFibrantRestrictions Y) (hYc : IsCompleteSegalSpace Y)
    (hZ : HasFibrantRestrictions Z) (hZc : IsCompleteSegalSpace Z) (φ : Y ⟶ Z) :
    IsEquivalence (firstRowMap φ) ↔ ∀ k, HigherCat.IsWeakEquivalence (φ.app k) := by
  have := quasicategory_flip_obj hY hYc.1 (op ⦋0⦌)
  have := quasicategory_flip_obj hZ hZc.1 (op ⦋0⦌)
  rw [isEquivalence_iff_isWeakEquivalence_classifyingSegalSpace_map]
  have h (k : SimplexCategoryᵒᵖ) : HigherCat.IsWeakEquivalence
      ((classifyingFunctor.map (firstRowMap φ)).app k) ↔ HigherCat.IsWeakEquivalence (φ.app k) :=
    (isWeakEquivalence_iff_of_square (NatTrans.congr_app (fromFirstRow.naturality φ) k)
      (isWeakEquivalence_fromClassifyingDiagram_app hY hYc.1 k)
      (isWeakEquivalence_fromClassifyingDiagram_app hZ hZc.1 k)).trans
        (isWeakEquivalence_iff_of_square (NatTrans.congr_app (toCoreDiagonal.naturality φ) k)
          (isWeakEquivalence_toCoreDiagonal_app_app hY hYc k)
          (isWeakEquivalence_toCoreDiagonal_app_app hZ hZc k)).symm
  exact ⟨fun H k => (h k).1 (H (op fun _ => k.unop)), fun H K => (h (op (K.unop 0))).2 (H _)⟩

/-- **The weak equivalences of complete Segal spaces are the maps that become equivalences of
infinity-categories.** -/
theorem isEquivalence_segalRow_map_iff {X Y : InftyNCat.{u} 1} (f : X ⟶ Y) :
    IsEquivalence (show (segalRow.obj X).carrier ⟶ (segalRow.obj Y).carrier from segalRow.map f) ↔
      levelwiseWeakEquivalences 1 f := by
  refine (isEquivalence_firstRowMap_iff (hasFibrantRestrictions_replacement _)
    (isCompleteSegalSpace_replacement (isCompleteSegalSpace_simplicialRow X.property))
    (hasFibrantRestrictions_replacement _)
    (isCompleteSegalSpace_replacement (isCompleteSegalSpace_simplicialRow Y.property)) _).trans ?_
  have h (k : SimplexCategoryᵒᵖ) := isWeakEquivalence_iff_of_square
    (NatTrans.congr_app (replacementUnit.naturality (simplicialRow.map f.hom)) k)
    (isWeakEquivalence_replacementUnit_app_app _ k) (isWeakEquivalence_replacementUnit_app_app _ k)
  refine ⟨fun H K => ?_, fun H k => (h k).1 (H _)⟩
  obtain ⟨k, rfl⟩ : ∃ k, K = fun _ => k := ⟨K 0, funext fun i => congrArg K (Subsingleton.elim _ _)⟩
  exact (h (op k)).2 (H _)

end InfinityCat
