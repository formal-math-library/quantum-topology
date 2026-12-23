import Canon.Bridge.Proofs.TensorCat.Ribbon

/-!
# The Gauss sums of a ribbon category

A ribbon category in the sense of `Canon.RibbonCategory` is a braided category with duals and a
ribbon structure `θ`, an automorphism of the identity functor. Its Gauss sums `Canon.gaussSum` and
`Canon.gaussSumInv` are the sums of `θ_X^ε · dim(X)^2` over the classes of simple objects, for `ε =
1` and `ε = -1`; when the category is fusion they are the Gauss sums `TensorCat.gaussSum` of the
pre-modular category.

## Main results

* `Published2.Links.TensorCat.ribbonEquiv`: ribbon categories correspond to ribbon structures.
* `Published2.Links.TensorCat.gaussSumInv_eq`, `Published2.Links.TensorCat.gaussSum_eq`: the Gauss
  sums agree.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.TensorCat

section Structures

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A braided category with duals is a ribbon category in the sense of `Canon.RibbonCategory` in the
same ways as it has a ribbon structure `θ : 𝟭 C ≅ 𝟭 C`: the twists of the objects are kept. -/
def ribbonEquiv : Canon.RibbonCategory C ≃ {θ : 𝟭 C ≅ 𝟭 C // IsRibbon θ} where
  toFun _ := ⟨otherTwist C, isRibbon_otherTwist C⟩
  invFun θ := toOtherRibbonCategory θ.1 θ.2
  left_inv _ := rfl
  right_inv _ := rfl

end Structures

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Canon.HasScalarEnd_o k (𝟙_ C)]
  [∀ s : Canon.SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Finite (Canon.SimpleClass C)]

/-- The Gauss sum `τ⁻` of a ribbon category, the sum of `θ_X⁻¹ · dim(X)^2` over the classes of
simple objects, is the Gauss sum `τ⁻` of the category with the corresponding ribbon structure
whenever the category is fusion. -/
theorem gaussSumInv_eq [R : Canon.RibbonCategory C] (h : IsFusion k C) :
    Canon.gaussSumInv k C = gaussSum k (ribbonEquiv C R).1 (-1) :=
  otherGaussSumInv_eq k (ribbonEquiv C R).2 ⟨h, (ribbonEquiv C R).2⟩

/-- The Gauss sum `τ⁺` of a ribbon category, the sum of `θ_X · dim(X)^2` over the classes of simple
objects, is the Gauss sum `τ⁺` of the category with the corresponding ribbon structure whenever the
category is fusion. -/
theorem gaussSum_eq [R : Canon.RibbonCategory C] (h : IsFusion k C) :
    Canon.gaussSum k C = gaussSum k (ribbonEquiv C R).1 1 :=
  otherGaussSum_eq k (ribbonEquiv C R).2 ⟨h, (ribbonEquiv C R).2⟩

end Published2.Links.TensorCat
