import Canon.CategoryTheory.Monoidal.Fusion.Morita
import Canon.Other.Proofs.Category.Fusion.Basic

/-!
# Multifusion categories: the proofs' version and the official one

Both versions bundle a rigid monoidal abelian linear category over a field, with bilinear tensor
product, finite-dimensional spaces of morphisms, finitely many simple objects up to isomorphism and
every object a finite direct sum of simple ones. They word the last two conditions differently: the
proofs count the isomorphism classes of simple objects and ask for a bicone that is a biproduct, the
official version lists representatives and asks for an isomorphism to the biproduct.

## Main results

* `isMultifusionCategory_iff`: the two conditions hold for the same categories.
* `multifusionCatEquiv`: the bundled multifusion categories correspond one to one, and
  `multifusionCatEquiv_mk` says that the category and all its structures stay the same.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory

namespace Published2.Links.Category

variable (k : Type w) [Field k]

section

variable (C : Type u) [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- A rigid monoidal abelian linear category is multifusion in the sense of the proofs exactly if
it is multifusion in the official sense. -/
theorem isMultifusionCategory_iff :
    Canon.IsMultifusionCategory k C ↔ CategoryTheory.IsMultifusionCategory k C := by
  have : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  constructor
  · intro h
    have := h.finite_simpleClass
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Canon.SimpleClass C)
    refine ⟨h.finiteDimensional_hom, fun X => ?_, n, fun i => (e.symm i).rep, fun X hX => ?_⟩
    · obtain ⟨m, S, hS, b, ⟨hb⟩, ⟨f⟩⟩ := h.isSemisimpleObject X
      exact ⟨m, S, hS, ⟨f ≪≫ biproduct.uniqueUpToIso S hb⟩⟩
    · refine ⟨e (Canon.SimpleClass.mk X), ?_⟩
      dsimp only
      rw [e.symm_apply_apply]
      exact (Canon.SimpleClass.rep_mk X).map Iso.symm
  · intro h
    obtain ⟨n, S, hS⟩ := h.exists_simple_representatives
    choose i hi using fun s : Canon.SimpleClass C => hS s.rep inferInstance
    refine
      { isSemisimpleObject := fun X => ?_
        finiteDimensional_hom := h.finiteDimensional_hom
        finite_simpleClass := Finite.of_injective i fun s t hst => ?_ }
    · obtain ⟨m, T, hT, ⟨f⟩⟩ := h.exists_iso_biproduct_simple X
      exact ⟨m, T, hT, biproduct.bicone T, ⟨biproduct.isBilimit T⟩, ⟨f⟩⟩
    · obtain ⟨f⟩ := hi s
      obtain ⟨g⟩ := hst ▸ hi t
      rw [← Canon.SimpleClass.mk_rep s, ← Canon.SimpleClass.mk_rep t]
      exact Canon.SimpleClass.mk_eq_mk_iff.2 ⟨f ≪≫ g.symm⟩

end

/-- The multifusion categories of the proofs correspond one to one to the official ones, with the
same category and the same structures on it. -/
def multifusionCatEquiv : Canon.MultifusionCat.{w, v, u} k ≃ MultiFus.{w, v, u} k where
  toFun S :=
    { carrier := S.carrier
      isMultifusion := (isMultifusionCategory_iff k S.carrier).1 S.isMultifusionCategory }
  invFun T :=
    { carrier := T.carrier
      isMultifusionCategory := (isMultifusionCategory_iff k T.carrier).2 T.isMultifusion }

/-- The correspondence takes a category with its structures, bundled by the proofs, to the same
category with the same structures in the official bundle. -/
theorem multifusionCatEquiv_mk (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
    [Canon.IsMultifusionCategory k C] [CategoryTheory.IsMultifusionCategory k C] :
    multifusionCatEquiv k (Canon.MultifusionCat.mk C) = MultiFus.mk C :=
  rfl

end Published2.Links.Category
