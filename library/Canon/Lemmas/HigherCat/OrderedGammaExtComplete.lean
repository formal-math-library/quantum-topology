import Canon.HigherCat.GammaComplete
import Canon.Lemmas.HigherCat.OrderSpaceAntisymm
import Canon.Lemmas.HigherCat.OrderSpaceComplete
import Canon.Lemmas.HigherCat.OrderedGammaInvertible

/-!
# Completeness of an ordered monoid with identity 2-morphisms

## Main results

* `HigherCat.isSymmetricMonoidalComplete_orderedGammaExt`: a partially ordered commutative
  monoid, with only identity 2-morphisms, is a symmetric monoidal complete 2-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The functor of a preordered commutative monoid with an antisymmetric preorder and a constant
second direction is a symmetric monoidal complete 2-fold Segal space. -/
theorem isSymmetricMonoidalComplete_orderedGammaExt (M : Type u) [CommMonoid M] [Preorder M]
    [MulLeftMono M] (h : ∀ x y : M, x ≤ y → y ≤ x → x = y) :
    IsSymmetricMonoidalComplete (orderedGammaExt M) := by
  have hC : ∀ m : SegalGamma, IsCompleteNFoldSegal ((orderedGammaExt M).obj m) := fun m =>
    isCompleteNFoldSegal_extension_ofSimplicial (X := orderSpace (MonoidChain M m))
      ((isCompleteSegalSpace_orderSpace_iff _).2 fun _ _ hcc' hc'c =>
        Subtype.ext (funext fun i => funext fun j => h _ _ (hcc' i j) (hc'c i j)))
  exact ⟨⟨fun m => (hC m).1, fun m k => (isSymmetricMonoidal_orderedGamma M).2 m
    (op ((initFunctor 1).obj k.unop))⟩, hC⟩

end HigherCat
