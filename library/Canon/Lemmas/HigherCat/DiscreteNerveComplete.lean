import Canon.Lemmas.HigherCat.DiscreteComplete
import Canon.Lemmas.HigherCat.DiscreteHom
import Canon.Lemmas.HigherCat.OneFoldSegal
import Mathlib.CategoryTheory.SingleObj

/-!
# Completeness of the nerve of a category with discrete levels

The nerve of a category `C`, viewed as a 1-uple simplicial space with discrete levels, is
always a 1-fold Segal space, and it is a complete 1-fold Segal space exactly when every
isomorphism of `C` is an identity arrow. The multiplicative monoid of natural numbers, as a
category with one object, satisfies this condition.

## Main results

* `HigherCat.discreteSpace.isNFoldSegal_nerve`: the nerve is a 1-fold Segal space.
* `HigherCat.discreteSpace.isCompleteNFoldSegal_nerve_iff`: the criterion for completeness.
* `HigherCat.discreteSpace.isCompleteNFoldSegal_nerve_singleObj_nat`: the nerve of the
  multiplicative monoid of natural numbers is complete.
-/

universe v u

open CategoryTheory Simplicial Opposite

namespace HigherCat

namespace discreteSpace

variable (C : Type u) [Category.{v} C]

/-- The nerve of a category, viewed as a 1-uple simplicial space with discrete levels, is a
1-fold Segal space. -/
theorem isNFoldSegal_nerve : IsNFoldSegal (discreteSpace.obj (nerve C)) :=
  (NUpleSimplicialSpace.isNFoldSegal_ofSimplicial_iff (X := nerve C ⋙ discrete)).2
    (isSegalSpace_comp_discrete_of_isStrictSegal (nerve C))

/-- The nerve of a category, viewed as a 1-uple simplicial space with discrete levels, is a
complete 1-fold Segal space exactly when every isomorphism of the category is an identity
arrow. -/
theorem isCompleteNFoldSegal_nerve_iff :
    IsCompleteNFoldSegal (discreteSpace.obj (nerve C)) ↔
      ∀ (a b : C) (f : a ⟶ b), IsIso f → ∃ h : a = b, f = eqToHom h :=
  (NUpleSimplicialSpace.isCompleteNFoldSegal_ofSimplicial_iff (X := nerve C ⋙ discrete)).trans
    (isCompleteSegalSpace_nerve_comp_discrete_iff C)

/-- The nerve of the multiplicative monoid of natural numbers, as a category with one object,
is with discrete levels a complete 1-fold Segal space: the only invertible natural number is
`1`. -/
theorem isCompleteNFoldSegal_nerve_singleObj_nat :
    IsCompleteNFoldSegal (discreteSpace.obj (nerve (SingleObj ℕ))) :=
  (isCompleteNFoldSegal_nerve_iff (SingleObj ℕ)).2 fun a b f hf => by
    obtain rfl : a = b := Subsingleton.elim _ _
    have h : @HMul.hMul ℕ ℕ ℕ _ (inv f) f = 1 := IsIso.hom_inv_id f
    exact ⟨rfl, Nat.eq_one_of_mul_eq_one_left h⟩

end discreteSpace

end HigherCat
