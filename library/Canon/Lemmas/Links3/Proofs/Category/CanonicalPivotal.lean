import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Other.Proofs.Category.Ribbon.Pivotal

/-!
# The pivotal structure of a ribbon category: two versions that agree

Let `C` be a braided monoidal category with right duals. A ribbon structure `Canon.RibbonCategory`
of a proof in the library is the same as a ribbon structure `CategoryTheory.RibbonCategory` of the
official library (`Published3.Links.CanonicalPivotal.ribbonCategoryEquiv`), and the isomorphism
`Canon.RibbonCategory.pivotalIso X` from an object to its double dual is then the canonical pivotal
map `CategoryTheory.RibbonCategory.canonicalPivotal X`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published3.Links.CanonicalPivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

variable (C) in
/-- A ribbon structure in the proof's sense is the same as one in the official sense: both are a
natural twist that satisfies the balance equation and is compatible with duals. -/
def ribbonCategoryEquiv : Canon.RibbonCategory C ≃ CategoryTheory.RibbonCategory C where
  toFun R :=
    { twist := R.twist
      twist_naturality := R.twist_naturality
      twist_tensor := R.twist_tensor
      twist_rightDual := R.twist_rightDual }
  invFun R :=
    { twist := R.twist
      twist_naturality := R.twist_naturality
      twist_tensor := R.twist_tensor
      twist_rightDual := R.twist_rightDual }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Corresponding ribbon structures have the same twist. -/
theorem twist_ribbonCategoryEquiv (R : Canon.RibbonCategory C) (X : C) :
    (ribbonCategoryEquiv C R).twist X = R.twist X :=
  rfl

/-- For a ribbon structure `R` in the proof's sense, the proof's isomorphism from an object `X` to
its double dual is the canonical pivotal map of the official ribbon structure with the same twist.
-/
theorem pivotalIso_hom_eq_canonicalPivotal [R : Canon.RibbonCategory C] (X : C) :
    letI := ribbonCategoryEquiv C R
    (Canon.RibbonCategory.pivotalIso X).hom = CategoryTheory.RibbonCategory.canonicalPivotal X :=
  rfl

/-- For a ribbon structure `R` in the official sense, the canonical pivotal map of an object `X` is
the proof's isomorphism from `X` to its double dual, for the proof's ribbon structure with the same
twist. -/
theorem canonicalPivotal_eq_pivotalIso_hom [R : CategoryTheory.RibbonCategory C] (X : C) :
    letI := (ribbonCategoryEquiv C).symm R
    CategoryTheory.RibbonCategory.canonicalPivotal X = (Canon.RibbonCategory.pivotalIso X).hom :=
  rfl

end Published3.Links.CanonicalPivotal
