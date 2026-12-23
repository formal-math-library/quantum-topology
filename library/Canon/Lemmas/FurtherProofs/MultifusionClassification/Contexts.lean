/-
Morita contexts over super vector spaces with any number of objects.
-/
import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Spec.Numbering
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.FiniteSets

/-!
# Morita contexts with any number of objects

The Morita contexts over super vector spaces on the finite sets `{0, …, n}` form one category, whose
morphisms may renumber the objects. The nerves of the contexts on a fixed finite set are a
simplicial space on which all maps of finite sets act.

## Main definitions

* `FurtherProofs.MultifusionClassification.contextNerve`: the nerves of the categories of contexts
  on fixed finite sets.
* `FurtherProofs.MultifusionClassification.Context`: the category of contexts on finite sets.
* `FurtherProofs.MultifusionClassification.Context.numbers`: the set of objects.
-/

universe u

open CategoryTheory HigherFusion Opposite

namespace FurtherProofs.MultifusionClassification

variable (k : Type u) [Field k]

theorem reindex_wittContext_id (n : ℕ) :
    WittContext.reindex.{u, u} (k := k) (id : Fin (n + 1) → Fin (n + 1)) = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

theorem reindex_wittContext_comp {l m n : ℕ} (f : Fin (l + 1) → Fin (m + 1))
    (g : Fin (m + 1) → Fin (n + 1)) : WittContext.reindex.{u, u} (k := k) (g ∘ f) =
      WittContext.reindex g ⋙ WittContext.reindex f :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The nerves of the categories of contexts, on which all maps of finite sets act. -/
noncomputable def contextNerve : FiniteSetsᵒᵖ ⥤ SSet.{u + 1} where
  obj S := nerve (WittContext.{u, u} k S.unop.last)
  map f := nerveMap (WittContext.reindex f.unop)
  map_id S := congrArg nerveMap (reindex_wittContext_id k S.unop.last)
  map_comp f g := congrArg nerveMap (reindex_wittContext_comp k g.unop f.unop)

/-- A context on a numbered finite set of objects. -/
structure Context where
  /-- The objects. -/
  objects : Numbers
  /-- The context. -/
  toWittContext : WittContext.{u, u} k objects.last

namespace Context

variable {k}

/-- The morphisms are weak equivalences that may renumber the objects. -/
instance : Category (Context k) where
  Hom X Y := (σ : X.objects ⟶ Y.objects) ×
    (X.toWittContext ⟶ (WittContext.reindex σ.toFun).obj Y.toWittContext)
  id X := ⟨𝟙 X.objects, 𝟙 X.toWittContext⟩
  comp f g := ⟨f.1 ≫ g.1, f.2 ≫ (WittContext.reindex f.1.toFun).map g.2⟩
  id_comp f := Sigma.ext rfl (heq_of_eq (Category.id_comp f.2))
  comp_id f := Sigma.ext rfl (heq_of_eq (Category.comp_id f.2))
  assoc f g h := Sigma.ext rfl (heq_of_eq ((Category.assoc _ _ _).trans (congrArg (f.2 ≫ ·)
    ((WittContext.reindex f.1.toFun).map_comp g.2
      ((WittContext.reindex g.1.toFun).map h.2)).symm)))

/-- The set of objects of a context. -/
def numbers : Context k ⥤ Numbers where
  obj X := X.objects
  map f := f.1

/-- Precomposition of the central functors with the parity of super vector spaces. -/
def parityAction : IdInvolution (Context k) where
  app X := ⟨𝟙 X.objects, (WittContext.parityAction X.objects.last).app X.toWittContext⟩
  naturality {X Y} f := by
    have h : f.2 ≫ (WittContext.reindex f.1.toFun).map
        ((WittContext.parityAction Y.objects.last).app Y.toWittContext) =
          (WittContext.parityAction X.objects.last).app X.toWittContext ≫ f.2 :=
      (WittContext.parityAction X.objects.last).naturality f.2
    exact congrArg (Sigma.mk f.1) h
  square X := Sigma.ext rfl (heq_of_eq
    ((WittContext.parityAction X.objects.last).square X.toWittContext))

end Context

end FurtherProofs.MultifusionClassification
