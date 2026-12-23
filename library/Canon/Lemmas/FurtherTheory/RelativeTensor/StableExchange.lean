import Canon.Lemmas.FurtherTheory.RelativeTensor.Exchange

/-!
# Exchanging the factors of a stable relative tensor product

Among presentable stable infinity-categories, too, the tensor product of `M` and `N` over a monoidal
infinity-category `A` is that of `N` and `M` over the reverse of `A`.

## Main results

* `InfinityCat.IsStableRelativeTensor.exchange`
-/

universe w

open CategoryTheory SSet Limits InfinityCat

namespace FurtherTheory

variable {A M N T : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}

/-- **Exchanging the factors**, among presentable stable infinity-categories: the tensor product of
`N` and `M` over the reverse of `A` is that of `M` and `N` over `A`. -/
theorem _root_.InfinityCat.IsStableRelativeTensor.exchange {P : pullback l r ⟶ T}
    (h : IsStableRelativeTensor.{w} (reversedMonoidal p) l r P) :
    IsStableRelativeTensor.{w} p r l ((pullbackSymmetry r l).hom ≫ P) :=
  ⟨h.1, h.2.1, isBalancedCocontinuous_exchange h.2.2.1, fun E hE hc hs =>
    exists_isEquivalence_restriction_exchange (h.2.2.2 E hE hc hs)⟩

end FurtherTheory
