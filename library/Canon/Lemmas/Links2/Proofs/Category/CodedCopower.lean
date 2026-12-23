/-
Copowers of a small abelian category by vector spaces as tensors of an enriched category.
-/
import Canon.Lemmas.Links2.Proofs.Category.LinearEnrichment
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Copower

/-!
# Copowers of a small abelian category by vector spaces

A copower `Canon.UnitVect.Copower k C` of a small linear abelian category `C` is a bifunctor
`(V, X) ↦ V ⊙ X` with a universal linear family `X ⟶ V ⊙ X` for every finite-dimensional space `V`.
Such copowers are the same as a choice of official tensors `CategoryTheory.EnrichedTensor` of all
`V` and `X`, for the enrichment of `C` over vector spaces: the bifunctor is determined by the
families.

## Main results

* `Published2.Links.CodedCopower.equiv`: copowers are choices of tensors.
-/

open CategoryTheory Canon.UnitVect Published2.Links.LinearEnrichment

universe w

noncomputable section

namespace Published2.Links.CodedCopower

variable {k : Type w} [Field k] {C : Type w} [Category.{w} C] [Abelian C] [Linear k C]

/-- Copowers with the same bifunctor and the same families are equal. -/
theorem copower_ext {c c' : Copower k C} (h : c.act = c'.act)
    (hι : ∀ V X v, c.ι V X v ≫ eqToHom (by rw [h]) = c'.ι V X v) : c = c' := by
  obtain ⟨act, ι, _, _, _⟩ := c
  obtain ⟨act', ι', _, _, _⟩ := c'
  obtain rfl : act = act' := h
  congr 1
  ext V X v
  simpa using hι V X v

/-- The bifunctor of copowers is determined by its objects and the universal families. -/
theorem ofFamily_obj (c : Copower k C) : Copower.ofFamily c.obj c.ι c.bijective = c := by
  let d := Copower.ofFamily c.obj c.ι c.bijective
  have hobj : ∀ V, d.act.obj V = c.act.obj V := fun V =>
    CategoryTheory.Functor.hext (fun _ => rfl) fun X Y g => heq_of_eq <| c.hom_ext fun v =>
      (d.ι_right V g v).trans (c.ι_right V g v).symm
  refine copower_ext (CategoryTheory.Functor.ext hobj fun V W f => ?_) fun V X v =>
    Category.comp_id _
  ext X
  rw [NatTrans.comp_app, NatTrans.comp_app, eqToHom_app, eqToHom_app]
  refine .trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact c.hom_ext fun v => (d.ι_left f X v).trans (c.ι_left f X v).symm

attribute [local instance] enriched

/-- Copowers of a small linear abelian category by finite-dimensional vector spaces are the same as
a choice of official tensors of all spaces of elements and all objects: the objects `V ⊙ X` and the
families `V → (X ⟶ V ⊙ X)` stay the same. -/
def equiv : Copower k C ≃
    ∀ (V : (code k).Obj) (X : C), EnrichedTensor (ModuleCat.{w} k) (.of k (Elem V)) X where
  toFun c V X := tensor (V := .of k (Elem V)) (c.ι V X) (c.bijective V X)
  invFun T := Copower.ofFamily (fun V X => (T V X).obj) (fun V X => (T V X).unit.hom) fun V X Z =>
    (isIso_tensorComparison_iff (V := .of k (Elem V)) (T V X).unit.hom Z).1
      ((T V X).isIso_comparison Z)
  left_inv := ofFamily_obj
  right_inv _ := rfl

end Published2.Links.CodedCopower

end
