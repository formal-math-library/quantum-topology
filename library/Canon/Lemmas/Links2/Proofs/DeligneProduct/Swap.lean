import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.Published2.DeligneSwap.External

/-!
# The symmetry of the Deligne tensor product

The two presentations of a Deligne tensor product with its factors exchanged are equal, for finite
tensor categories and for finite bimodule categories.

## Main results

* `Published2.Links.DeligneProduct.swap_eq`: finite tensor categories.
* `Published2.Links.DeligneProduct.swap_heq`: finite bimodule categories.
-/

namespace Published2.Links.DeligneProduct

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

variable {k : Type w} [Field k]

/-- The presentation of `E` as `D ⊠ C` that the proofs make of one as `C ⊠ D` is the official
one. -/
theorem swap_eq {C D E : FinTensorCat.{w, v, u} k} (T : FinTensorCat.Product C D E) :
    T.swap = DeligneSwap.product T := by
  have h : T.swap.monoidal = (DeligneSwap.product T).monoidal := by
    refine Functor.Monoidal.ext T.swap_ε (funext₂ fun x y => T.swap_μ x.2 y.2 x.1 y.1) ?_
      (funext₂ fun x y => ?_)
    · exact (congrArg (fun t => t ≫ η T.functor) (T.functor.map_id _)).trans (Category.id_comp _)
    · exact (congrArg (fun t => t ≫ δ T.functor x.swap y.swap) (T.functor.map_id _)).trans
        (Category.id_comp _)
  exact congrArg (fun m => @FinTensorCat.Product.mk _ _ _ _ _ _ m T.isDeligneTensorProduct.flip) h

section External

variable {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A₁ B₁}
  {N : FinBimodCat k A₂ B₂} {TA TA' : FinTensorCat.Product A₁ A₂ A}
  {TB TB' : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}

/-- Two presentations of a bimodule category as a product are equal when the presentations of the
acting tensor categories, the functors and the comparisons of the actions are. -/
theorem external_heq (hA : TA = TA') (hB : TB = TB') {X : FinBimodCat.ExternalProduct M N TA TB P}
    {Y : FinBimodCat.ExternalProduct M N TA' TB' P} (h : X.functor = Y.functor)
    (hl : @X.leftIso ≍ @Y.leftIso) (hr : @X.rightIso ≍ @Y.rightIso) : X ≍ Y := by
  subst hA hB
  cases X
  cases Y
  cases h
  cases hl
  cases hr
  rfl

/-- The presentation of `P` as `N ⊠ M` that the proofs make of one as `M ⊠ N` is the official one,
the tensor categories that act being presented as in `swap_eq`. -/
theorem swap_heq (X : FinBimodCat.ExternalProduct M N TA TB P) :
    X.swap ≍ DeligneSwap.external X :=
  external_heq (swap_eq TA) (swap_eq TB) rfl HEq.rfl HEq.rfl

end External

end Published2.Links.DeligneProduct
