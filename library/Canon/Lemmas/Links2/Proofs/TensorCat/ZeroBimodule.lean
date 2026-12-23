/-
The zero bimodule category in the proofs and officially.
-/
import Canon.Lemmas.TensorCat.ZeroBimodule
import Canon.Published2.ZeroBimodule
import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# The zero bimodule category

The proofs and the official definition take different one-point categories for the zero bimodule
category between two finite tensor categories. The two are equivalent in the bicategory of finite
bimodule categories, and under the equivalence the functors of the proofs to and from the zero
bimodule category are the official zero functors.

## Main definitions

* `Published2.Links.ZeroBimodule.zeroEquivalence`: the two zero bimodule categories are equivalent.
* `Published2.Links.ZeroBimodule.toZeroIso`, `Published2.Links.ZeroBimodule.ofZeroIso`: the functors
  to and from the zero bimodule category are zero functors.
-/

noncomputable section

namespace Published2.Links.ZeroBimodule

open CategoryTheory Bicategory Limits TensorCat
open Published2.ZeroBimodule

universe w v u

variable {k : Type w} [Field k] {A B : FinTensorCat.{w, v, u} k}

/-- Two bimodule functors whose values are zero objects are isomorphic. -/
def isoOfIsZero {M N : FinBimodCat k A B} {F F' : M ⟶ N} (h : ∀ m, IsZero (F.toFunctor.obj m))
    (h' : ∀ m, IsZero (F'.toFunctor.obj m)) : F ≅ F' where
  hom := ⟨{ app := fun m => (h m).to_ _, naturality := fun _ _ _ => (h _).eq_of_src _ _ },
    fun _ _ => (h _).eq_of_src _ _, fun _ _ => (h _).eq_of_src _ _⟩
  inv := ⟨{ app := fun m => (h' m).to_ _, naturality := fun _ _ _ => (h' _).eq_of_src _ _ },
    fun _ _ => (h' _).eq_of_src _ _, fun _ _ => (h' _).eq_of_src _ _⟩
  hom_inv_id := BimoduleFunctor.hom_ext <| NatTrans.ext <| funext fun _ => (h _).eq_of_src _ _
  inv_hom_id := BimoduleFunctor.hom_ext <| NatTrans.ext <| funext fun _ => (h' _).eq_of_src _ _

variable (A B) in
/-- **The zero bimodule category of the proofs is equivalent to the official one**, for any two
finite tensor categories. -/
def zeroEquivalence : FinBimodCat.zero A B ≌ zero A B :=
  .mkOfAdjointifyCounit (f := zeroFunctor _ _) (g := zeroFunctor _ _)
    (isoOfIsZero (fun _ => FinBimodCat.zero_isZero _) fun _ => FinBimodCat.zero_isZero _)
    (isoOfIsZero (fun _ => ZeroCategory.isZero _) fun _ => ZeroCategory.isZero _)

/-- **The functor of the proofs from a finite bimodule category to the zero bimodule category**,
followed by the equivalence with the official zero bimodule category, is the official zero
functor. -/
def toZeroIso (M : FinBimodCat k A B) :
    FinBimodCat.toZero M ≫ (zeroEquivalence A B).hom ≅ zeroFunctor M (zero A B) :=
  isoOfIsZero (fun _ => ZeroCategory.isZero _) fun _ => ZeroCategory.isZero _

/-- **The functor of the proofs from the zero bimodule category to a finite bimodule category**,
after the equivalence with the official zero bimodule category, is the official zero functor. -/
def ofZeroIso (M : FinBimodCat k A B) :
    (zeroEquivalence A B).inv ≫ FinBimodCat.ofZero M ≅ zeroFunctor (zero A B) M :=
  isoOfIsZero (fun _ => FinBimodCat.isZero_zeroObject M)
    fun _ => (exists_isZero M).choose_spec

end Published2.Links.ZeroBimodule
