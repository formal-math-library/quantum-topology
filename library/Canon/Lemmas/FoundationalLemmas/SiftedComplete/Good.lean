/-
Good symmetric monoidal infinity-categories in terms of the tensor product of two variables.
-/
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.Binary

/-!
# Good symmetric monoidal infinity-categories

`InfinityCat.IsGood` asks the tensor products of any number of factors to preserve small sifted
colimits in each variable. The source asks this of the tensor product of two variables, as a functor
on the product of two copies.

## Main results

* `FoundationalLemmas.isGood_iff_forall_isTensorProduct`
-/

open CategoryTheory SSet InfinityCat

universe u

namespace FoundationalLemmas

/-- A symmetric monoidal infinity-category is good exactly when it has small sifted colimits and its
tensor product, as a functor of two variables, preserves them. -/
theorem isGood_iff_forall_isTensorProduct (C : SymmetricMonoidalInfinityCategory.{u + 1}) :
    IsGood C.proj ↔ ∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
      HasColimitsOfShape K (underlying C.proj : SSet.{u + 1}) ∧
        ∀ T, C.IsTensorProduct T → PreservesColimitsOfShape K T :=
  isSiftedComplete_iff_forall_isTensorProduct C

end FoundationalLemmas
