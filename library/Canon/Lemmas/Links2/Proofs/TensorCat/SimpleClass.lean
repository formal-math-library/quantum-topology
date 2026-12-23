import Canon.Other.Proofs.Category.Semisimple.Defs
import Canon.TensorCat.Simples

/-!
# Isomorphism classes of simple objects

`Canon.SimpleClass C` and `TensorCat.SimpleClass C` are both the set `O(C)` of isomorphism classes
of simple objects of a category with zero morphisms.

## Main results

* `Published2.Links.SimpleClass.equiv`: the bijection of the two sets; it keeps the class of every
  simple object (`Published2.Links.SimpleClass.equiv_mk`).
* `Published2.Links.SimpleClass.nonempty_rep_iso_out`: the chosen objects of a class are isomorphic.
* `Published2.Links.SimpleClass.simpleRank_eq`: the two ranks of a category are equal.
-/

universe v u

open CategoryTheory Limits

namespace Published2.Links.SimpleClass

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The isomorphism classes of simple objects in the sense of the proofs are those in the official
sense, for every category with zero morphisms. -/
def equiv : Canon.SimpleClass C ≃ TensorCat.SimpleClass C :=
  Quotient.congrRight fun _ _ => Iff.rfl

/-- The class of a simple object goes to the official class of the same object. -/
theorem equiv_mk (X : C) [Simple X] :
    equiv (Canon.SimpleClass.mk X) = TensorCat.SimpleClass.mk X :=
  rfl

/-- A simple object lies in a class of the proofs exactly when it lies in the official class. -/
theorem mk_eq_iff (X Y : C) [Simple X] [Simple Y] :
    Canon.SimpleClass.mk X = Canon.SimpleClass.mk Y ↔
      TensorCat.SimpleClass.mk X = TensorCat.SimpleClass.mk Y :=
  equiv.apply_eq_iff_eq.symm

/-- The chosen object of a class of the proofs is isomorphic to the chosen object of the official
class. -/
theorem nonempty_rep_iso_out (s : Canon.SimpleClass C) : Nonempty (s.rep ≅ (equiv s).out) := by
  have h : equiv (Canon.SimpleClass.mk s.rep) = TensorCat.SimpleClass.mk (equiv s).out :=
    (congrArg equiv (Quotient.out_eq s)).trans (Quotient.out_eq (equiv s)).symm
  exact Quotient.exact h

variable (C) in
/-- The number of isomorphism classes of simple objects is the same in both senses. -/
theorem simpleRank_eq : Canon.simpleRank C = TensorCat.rank C :=
  Nat.card_congr equiv

end Published2.Links.SimpleClass
