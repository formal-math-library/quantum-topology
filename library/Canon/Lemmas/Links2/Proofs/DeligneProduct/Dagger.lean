import Canon.Lemmas.TensorCat.DeligneProductDagger
import Canon.Published3.Category.LinearTensorDagger

/-!
# The dagger of a product of linear categories

The linear product of two complex linear dagger categories has the dagger `f ⊗ g ↦ f† ⊗ g†`. The
antilinear map `TensorCat.LinearProduct.daggerₛₗ` with which the proofs build the dagger of a
Deligne product is the official one, `Published3.LinearTensor.dagger`.

## Main statements

* `Published2.Links.DaggerProduct.daggerₛₗ_eq_dagger`
-/

open CategoryTheory TensorCat

universe v u₁ u₂

namespace Published2.Links.DaggerProduct

/-- **The dagger of a linear product.** For all complex linear dagger categories `K` and `L` and all
pairs `p` and `q` of objects, the antilinear map of the proofs from the morphisms `p ⟶ q` of the
linear product to the morphisms `q ⟶ p` is the official one. -/
theorem daggerₛₗ_eq_dagger {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear ℂ K]
    [DaggerCategory K] {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear ℂ L]
    [DaggerCategory L] (p q : LinearProduct ℂ K L) (f : p ⟶ q) :
    LinearProduct.daggerₛₗ p q f =
      Published3.LinearTensor.dagger (⟨p.1, p.2⟩ : LinearTensor ℂ K L) ⟨q.1, q.2⟩ f :=
  rfl

end Published2.Links.DaggerProduct
