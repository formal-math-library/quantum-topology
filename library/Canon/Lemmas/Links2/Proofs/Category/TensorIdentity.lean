import Canon.Bridge.Proofs.SymmetricMonoidal.Data

/-!
# The tensor product of two identities: the proofs' version and the official one

In a bicategory with a tensor product pseudofunctor the tensor product of two identities is
isomorphic to an identity. The proofs take this isomorphism from the data of a symmetric monoidal
bicategory, the official version from a tensor product with an associator. Both are the unit
constraint of the tensor product pseudofunctor.
-/

universe w v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Published2.Links.Category

/-- In a symmetric monoidal bicategory of the proofs, the isomorphism from `𝟙 a ⊗ 𝟙 b` to the
identity of `a ⊗ b` is the official one for the same tensor product, whatever the associator. -/
theorem tensorId_eq_tensorIdIso {B : Type u} [Bicategory.{w, v} B]
    [Canon.SymmetricMonoidalBicategoryData B]
    (e : tensorLeftAssoc (Canon.SymmetricMonoidalBicategoryData.tensor (B := B)) ≌
      tensorRightAssoc (Canon.SymmetricMonoidalBicategoryData.tensor (B := B))) (a b : B) :
    Canon.SymmetricMonoidalBicategoryData.tensorId a b =
      TensorAssociator.tensorIdIso ⟨Canon.SymmetricMonoidalBicategoryData.tensor, e⟩ a b :=
  rfl

/-- An official symmetric monoidal bicategory, read as one of the proofs, keeps the isomorphism from
`𝟙 a ⊗ 𝟙 b` to the identity of `a ⊗ b`. -/
theorem tensorId_symMonData (M : SymMonBicat.{w, v, u}) (a b : M.carrier) :
    @Canon.SymmetricMonoidalBicategoryData.tensorId _ _ (Canon.Bridge.symMonData M) a b =
      M.monoidal.tensorIdIso a b :=
  rfl

end Published2.Links.Category
