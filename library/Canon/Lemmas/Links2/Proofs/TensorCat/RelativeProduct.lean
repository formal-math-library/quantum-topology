import Canon.BraidedDualizability.Base.Proofs.Universal

/-!
# Relative Deligne–Kelly products

A balanced functor `Canon.BalancedFunctor` out of two module categories and the balanced functor
`TensorCat.BalancedFunctor` with the same underlying functor and balancing are universal among
cocontinuous balanced functors at the same time.

## Main result

* `Published2.Links.TensorCat.isBalancedDeligneKellyProduct_iff`: the universal properties
  `Canon.BalancedFunctor.IsBalancedDeligneKellyProduct` and
  `PrTensor.IsRelativeDeligneKellyProduct` agree for every balanced functor.
-/

universe u

open CategoryTheory MonoidalCategory

namespace Published2.Links.TensorCat

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [MonoidalCategory A]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction A M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction A N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]

/-- A balanced functor is a relative Deligne–Kelly product in the sense of
`Canon.BalancedFunctor.IsBalancedDeligneKellyProduct` exactly if the same functor with the same
balancing is one in the sense of `PrTensor.IsRelativeDeligneKellyProduct`. -/
theorem isBalancedDeligneKellyProduct_iff (B : Canon.BalancedFunctor k A M N P) :
    B.IsBalancedDeligneKellyProduct ↔
      PrTensor.IsRelativeDeligneKellyProduct k (TensorCat.BalancedFunctor.ofOther B) :=
  (BraidedDualizability.isRelativeDeligneKellyProduct_iff
    (TensorCat.BalancedFunctor.ofOther B)).symm

end Published2.Links.TensorCat
