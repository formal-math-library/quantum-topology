import Canon.Lemmas.SharedLemmasB.Proofs.GlobalDimension

/-!
# Squared norms and global dimensions of fusion categories in two versions

A simple object `X` of a fusion category has a squared norm, the product of the two traces that an
isomorphism `ψ : X ≅ Xᘁᘁ` gives, and the global dimension is the sum of the squared norms of the
simple objects. The library has these numbers for the fusion categories `Canon.IsFusionCategory`,
whose abelian, rigid and bilinear structures are instances, and for the fusion categories
`TensorCat.IsFusion`, where they are properties. For given structures the fusion categories of the
two kinds are the same, by `TensorCat.IsFusion.toOtherFusionCategory` and
`TensorCat.IsFusion.of_otherFusionCategory`, and so are the numbers.

## Main results

* `Published.Links.GlobalDimension.squaredNormOf_eq`: the products of traces that an isomorphism
  `ψ : X ≅ Xᘁᘁ` gives agree.
* `Published.Links.GlobalDimension.squaredNorm_eq`: the squared norms of simple objects agree.
* `Published.Links.GlobalDimension.globalDim_eq`: the global dimensions agree.
-/

universe w v u

open CategoryTheory MonoidalCategory

namespace Published.Links.GlobalDimension

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [Canon.IsFusionCategory k C]

variable {C} in
/-- The number `Canon.squaredNormOf` that an isomorphism `ψ` of a simple object with its double dual
gives is the number `TensorCat.squaredNormOf`: both are the product of the left trace of `ψ` and
the right trace of its inverse. The field need not be algebraically closed. -/
theorem squaredNormOf_eq [TensorCat.IsFusion k C] {X : C} [Simple X] (ψ : X ≅ ((Xᘁ : C)ᘁ : C)) :
    Canon.squaredNormOf k ψ = TensorCat.squaredNormOf k ψ :=
  congrArg₂ (· * ·) (TensorCat.otherEndScalar_eq k _) (TensorCat.otherEndScalar_eq k _)

variable [IsAlgClosed k]

variable {C} in
/-- The squared norm `Canon.squaredNorm` of a simple object of a fusion category over an
algebraically closed field is the squared norm `TensorCat.squaredNorm`. -/
theorem squaredNorm_eq [TensorCat.IsFusion k C] (X : C) [Simple X] :
    Canon.squaredNorm k X = TensorCat.squaredNorm k X :=
  (SharedLemmasB.GlobalDim.squaredNorm_eq k X).symm

/-- The global dimension `Canon.globalDim` of a fusion category over an algebraically closed field
is the global dimension `TensorCat.globalDim`. -/
theorem globalDim_eq : Canon.globalDim k C = TensorCat.globalDim k C :=
  (SharedLemmasB.GlobalDim.globalDim_eq k C).symm

end Published.Links.GlobalDimension
