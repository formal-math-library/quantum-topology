import Canon.Bridge.Proofs.TensorCat.Ribbon

/-!
# The value of the Hopf link labelled by the weighted sum of the simple objects

For a ribbon fusion category, `Canon.kirbyHopfValue` is the sum of the entries of the S-matrix
weighted by the dimensions of the simple objects, and `TensorCat.hopfValue` is this sum for the
ribbon structure given by the twist. They are the same scalar.

## Main results

* `Published2.Links.HopfValue.kirbyHopfValue_eq_hopfValue`: for every ribbon fusion category in the
  sense of `Canon.RibbonCategory` and `Canon.IsFusionCategory`.
* `Published2.Links.HopfValue.hopfValue_eq_kirbyHopfValue`: for every ribbon structure on a fusion
  category in the sense of `TensorCat.IsPremodular`.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

namespace Published2.Links.HopfValue

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C]

/-- The value of the Hopf link with both components labelled by the weighted sum of the simple
objects of a ribbon fusion category, in the sense of `Canon.kirbyHopfValue`, is the value
`TensorCat.hopfValue` for the twist of the category. -/
theorem kirbyHopfValue_eq_hopfValue [Canon.RibbonCategory C] [Canon.IsFusionCategory k C]
    [Finite (Canon.SimpleClass C)] :
    Canon.kirbyHopfValue k C = hopfValue k (otherTwist C) :=
  otherKirbyHopfValue_eq k (isRibbon_otherTwist C)
    ⟨IsFusion.of_otherFusionCategory k C, isRibbon_otherTwist C⟩

variable {C}

/-- The value of the Hopf link `TensorCat.hopfValue` of a pre-modular category with ribbon structure
`θ` is the value `Canon.kirbyHopfValue` of the ribbon category that `θ` makes of it. -/
theorem hopfValue_eq_kirbyHopfValue [Finite (Canon.SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C}
    (h : IsPremodular k θ) :
    letI := toOtherRibbonCategory θ h.2
    haveI := h.1
    haveI := IsFusion.toOtherFusionCategory k C
    hopfValue k θ = Canon.kirbyHopfValue k C :=
  haveI := h.1
  haveI := IsFusion.toOtherFusionCategory k C
  (otherKirbyHopfValue_eq k h.2 h).symm

end Published2.Links.HopfValue
