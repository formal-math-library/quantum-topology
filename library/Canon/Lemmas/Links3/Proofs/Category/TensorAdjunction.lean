import Canon.Bridge.Proofs.SymmetricMonoidal.Data
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.TensorAdjunction
import Canon.Published3.Category.TensorAdjunction

/-!
# The tensor product of two adjunctions

In a symmetric monoidal bicategory the tensor product of two adjunctions that is made from its data
alone is the official one.

## Main results

* `Published3.Links.TensorAdjunction.tensor_eq`
-/

universe w v u

open CategoryTheory Bicategory

namespace Published3.Links.TensorAdjunction

/-- The value of the tensor product at the pair of two adjunctions is their tensor product. -/
theorem tensor_eq (M : SymMonBicat.{w, v, u}) {a a' b b' : M.carrier} {f : a ⟶ b} {g : b ⟶ a}
    {f' : a' ⟶ b'} {g' : b' ⟶ a'} (adj : f ⊣ g) (adj' : f' ⊣ g') :
    letI := Canon.Bridge.symMonData M
    Canon.BicatAdjunction.tensor adj adj' = Published3.tensorAdjunction M.monoidal adj adj' :=
  rfl

end Published3.Links.TensorAdjunction
