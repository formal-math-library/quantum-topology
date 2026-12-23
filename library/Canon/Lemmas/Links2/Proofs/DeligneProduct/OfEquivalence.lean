/-
The Deligne tensor product of bimodule categories along equivalences of the factors: the notion of
the proofs and the official one.
-/
import Canon.Lemmas.TensorCat.ExternalProductTransport
import Canon.Published2.ExternalProduct.OfEquivalence

/-!
# The Deligne tensor product along equivalences of the factors

A presentation of a finite bimodule category as `M ⊠ N` is one as `M' ⊠ N'` for bimodule categories
`M'` and `N'` that are equivalent to `M` and `N`.  The construction
`TensorCat.FinBimodCat.ExternalProduct.precomp` of the proofs is the official one.

## Main result

* `Published2.Links.DeligneProduct.precomp_eq_ofEquivalence`
-/

open CategoryTheory TensorCat

namespace Published2.Links.DeligneProduct

universe w v u

variable {k : Type w} [Field k] {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k}
  {M M' : FinBimodCat k A₁ B₁} {N N' : FinBimodCat k A₂ B₂}
  {TA : FinTensorCat.Product A₁ A₂ A} {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}

/-- **Equivalences of the factors.**  For every presentation `X` of a finite bimodule category as
`M ⊠ N` and all equivalences `F : M' → M` and `G : N' → N` of bimodule categories, the presentation
as `M' ⊠ N'` of the proofs is the official one. -/
theorem precomp_eq_ofEquivalence (X : FinBimodCat.ExternalProduct M N TA TB P) (F : M' ⟶ M)
    (G : N' ⟶ N) [F.toFunctor.IsEquivalence] [G.toFunctor.IsEquivalence] :
    X.precomp F G = ExternalProduct.ofEquivalence X F G := by
  refine (FinBimodCat.ExternalProduct.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_, heq_of_eq ?_⟩
  · funext a₁ a₂ m n
    exact Iso.ext rfl
  · funext m n b₁ b₂
    exact Iso.ext rfl

end Published2.Links.DeligneProduct
