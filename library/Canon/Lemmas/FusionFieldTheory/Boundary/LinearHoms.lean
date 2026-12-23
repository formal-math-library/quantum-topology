/-
Whiskering of bimodule transformations is linear.
-/
import Canon.TensorCat.FinBimodEnd
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Composition of bimodule functors is linear in the transformations

In the bicategory of finite bimodule categories between two finite tensor categories,
precomposition and postcomposition with a bimodule functor are linear functors between the
categories of bimodule functors, the transformations being added and scaled objectwise.

* `TensorCat.FinBimodCat.additive_precomp`, `linear_precomp`: precomposition.
* `TensorCat.FinBimodCat.additive_postcomp`, `linear_postcomp`: postcomposition.
-/

open CategoryTheory

universe w v u

noncomputable section

namespace TensorCat.FinBimodCat

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, u} k} {M N : FinBimodCat k C D}

/-- Precomposition with a bimodule functor is additive. -/
instance additive_precomp (P : FinBimodCat k C D) (f : M ⟶ N) :
    (Bicategory.precomp P f).Additive where
  map_add := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun _ ↦ rfl))

/-- Precomposition with a bimodule functor is linear. -/
instance linear_precomp (P : FinBimodCat k C D) (f : M ⟶ N) :
    (Bicategory.precomp P f).Linear k where
  map_smul _ _ := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun _ ↦ rfl))

/-- Postcomposition with a bimodule functor is additive. -/
instance additive_postcomp (P : FinBimodCat k C D) (f : M ⟶ N) :
    (Bicategory.postcomp P f).Additive where
  map_add := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun _ ↦
    have := f.isRightExactLinear.1
    f.toFunctor.map_add))

/-- Postcomposition with a bimodule functor is linear. -/
instance linear_postcomp (P : FinBimodCat k C D) (f : M ⟶ N) :
    (Bicategory.postcomp P f).Linear k where
  map_smul _ _ := BimoduleFunctor.hom_ext (NatTrans.ext (funext fun _ ↦
    have := f.isRightExactLinear.2.1
    f.toFunctor.map_smul _ _))

end TensorCat.FinBimodCat
