/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.HigherFusion.FusionTwo.Classification.Witt
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.SuperClassOf
import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.SuperWittEquivalence
import Canon.Lemmas.ShortProofs.WittVertices.PiZero

/-!
# The components of the Witt space over super vector spaces

The vertices of the Witt space are contexts on one object, and each of them has a braided fusion
category with Müger centre `sVec`.  Those of two vertices in the same component are super Witt
equivalent.

* `HigherFusion.SVectNondegenerate.superClass`: the class in the super Witt group.
* `HigherFusion.WittContext.superClass_endUnit_reindex`: the classes at two objects of a context.
* `HigherFusion.isSuperWittEquivalent_of_mk_eq`: vertices in the same component.
-/

universe u

open CategoryTheory Simplicial TensorCat SuperBraidedFusionCat
  ShortProofs.HigherFusion.WittVertices

namespace HigherFusion

variable {k : Type u} [Field k]

namespace SVectNondegenerate

instance instAdditiveEmbedding (A : SVectNondegenerate k) : A.embedding.Additive :=
  A.embedding_linear.1

instance instLinearEmbedding (A : SVectNondegenerate k) : A.embedding.Linear k :=
  A.embedding_linear.2.1

instance instFullEmbedding (A : SVectNondegenerate k) : A.embedding.Full :=
  A.embedding_linear.2.2.1

instance instFaithfulEmbedding (A : SVectNondegenerate k) : A.embedding.Faithful :=
  A.embedding_linear.2.2.2

variable [IsAlgClosed k] [CharZero k]

/-- The class of a braided fusion category with Müger centre `sVec` in the super Witt group. -/
noncomputable def superClass (A : SVectNondegenerate k) : SuperClass k :=
  SuperBraidedFusionCat.superClass
    (exists_isBraidedEquivalent_superBraidedFusionCat A.essImage_embedding).choose

/-- The classes are equal exactly for super Witt equivalent categories. -/
theorem superClass_eq_iff {A B : SVectNondegenerate k} :
    A.superClass = B.superClass ↔ IsSuperWittEquivalent k A.embedding B.embedding :=
  (isSuperWittEquivalent_iff_superClass_eq A.essImage_embedding B.essImage_embedding
    (exists_isBraidedEquivalent_superBraidedFusionCat A.essImage_embedding).choose_spec
    (exists_isBraidedEquivalent_superBraidedFusionCat B.essImage_embedding).choose_spec).symm

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.isFusion in
/-- Equivalent categories have the same class. -/
theorem superClass_eq_of_hom {A B : SVectNondegenerate k} (f : A ⟶ B) :
    A.superClass = B.superClass := by
  obtain ⟨h₁, h₂, h₃⟩ := f.equivalence
  have h : IsBraidedEquivalent k A.carrier B.carrier :=
    ⟨f.functor, inferInstance, IsTensorFunctor.of_isEquivalence f.functor, inferInstance⟩
  exact superClass_eq_of_isBraidedEquivalent
    (((exists_isBraidedEquivalent_superBraidedFusionCat A.essImage_embedding).choose_spec.trans
      h).trans
        (exists_isBraidedEquivalent_superBraidedFusionCat B.essImage_embedding).choose_spec.symm)

section Models

variable {A : Type*} [Category.{u} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
  [BraidedCategory A] [IsFusion k A]
  {e : (SuperVec k).1 ⥤ A} [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]

omit [IsAlgClosed k] [CharZero k] in
/-- Every braided fusion category with `sVec` as Müger centre is braided equivalent to one of the
bundled ones. -/
theorem exists_isBraidedEquivalent (he : e.essImage = mugerCenter A) :
    ∃ B : SVectNondegenerate k, IsBraidedEquivalent k B.carrier A := by
  obtain ⟨D, _, _, _, _, _, hF, e₀, _, he₀, h₀, h⟩ := exists_isBraidedEquivalent_of_essImage_eq he
  exact ⟨⟨D, e₀, he₀, h₀⟩, h⟩

end Models

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.isFusion
  SuperBraidedFusionCat.embBraided SuperBraidedFusionCat.embAdditive
  SuperBraidedFusionCat.embLinear SuperBraidedFusionCat.embFull
  SuperBraidedFusionCat.embFaithful in
/-- Every element of the super Witt group is the class of a category. -/
theorem superClass_surjective : Function.Surjective (superClass (k := k)) := by
  intro x
  obtain ⟨C, rfl⟩ := SuperBraidedFusionCat.superClass_surjective x
  obtain ⟨A, h⟩ := exists_isBraidedEquivalent (essImage_emb_eq_mugerCenter C)
  exact ⟨A, superClass_eq_of_isBraidedEquivalent
    ((exists_isBraidedEquivalent_superBraidedFusionCat A.essImage_embedding).choose_spec.trans h)⟩

end SVectNondegenerate

variable [IsAlgClosed k] [CharZero k]

namespace WittContext

/-- The braided fusion categories of two objects of a context have the same class. -/
theorem superClass_endUnit_reindex {n : ℕ} (X : WittContext.{u, u} k n)
    (f g : Fin 1 → Fin (n + 1)) :
    (endUnit ((WittContext.reindex f).obj X)).superClass =
      (endUnit ((WittContext.reindex g).obj X)).superClass := by
  obtain ⟨x⟩ := (X.2.2.1 (g 0) (f 0)).1
  have hx := ((X.2.2.1 (g 0) (f 0)).2 x x).1.isWittEquivalenceOver
  have h := isNondegenerateOver X
  have h₁ := isFusion X
  have h₂ := fun i => (h i).linear.1
  have h₃ := fun i => (h i).linear.2
  have h₄ := fun i => (h i).fullyFaithful.1
  have h₅ := fun i => (h i).fullyFaithful.2
  exact SVectNondegenerate.superClass_eq_iff.2
    (hx.isSuperWittEquivalent (h (f 0)).essImage_eq (h (g 0)).essImage_eq)

end WittContext

open WittContext

/-- The class in the super Witt group of a component of the Witt space. -/
noncomputable def superClassOfComponent : SSet.π₀ (witt k).X → SuperClass k :=
  SSet.π₀.lift (fun X => (endUnit (X.obj 0)).superClass) fun X Y e => by
    obtain ⟨s, rfl, rfl⟩ := e
    exact (SVectNondegenerate.superClass_eq_of_hom
      (endUnitMap ((reindex _).map (ComposableArrows.hom s)))).trans
        (superClass_endUnit_reindex _ _ _)

/-- The class of the component of a vertex. -/
theorem superClassOfComponent_mk (X : (witt k).X _⦋0⦌) :
    superClassOfComponent (SSet.π₀.mk X) = (endUnit (X.obj 0)).superClass := rfl

/-- **Two vertices in the same component of the Witt space** have super Witt equivalent braided
fusion categories. -/
theorem isSuperWittEquivalent_of_mk_eq {X Y : (witt k).X _⦋0⦌} (h : SSet.π₀.mk X = SSet.π₀.mk Y) :
    IsSuperWittEquivalent k (endUnit (X.obj 0)).embedding (endUnit (Y.obj 0)).embedding :=
  SVectNondegenerate.superClass_eq_iff.1 (congrArg superClassOfComponent h)

/-- Every element of the super Witt group is the class of a component of the Witt space. -/
theorem superClassOfComponent_surjective :
    Function.Surjective (superClassOfComponent (k := k)) := by
  intro x
  obtain ⟨A, rfl⟩ := SVectNondegenerate.superClass_surjective x
  exact ⟨SSet.π₀.mk (ComposableArrows.mk₀ (Delooping.context A)),
    (SVectNondegenerate.superClass_eq_of_hom (toContextUnit A)).symm⟩

end HigherFusion
