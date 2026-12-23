/-
The shear map of a Γ-space: the notion of the proofs and the official one.
-/
import Canon.HigherCat.PicardCompletion.Witnesses.GrouplikeGamma
import Canon.Published2.SegalGamma.Shear

/-!
# The shear map of a Γ-space

The shear map `HigherCat.gammaShear` of the proofs is the official shear map of a `Γ`-space.
-/

universe u

open CategoryTheory

namespace Published2.Links.SegalGamma

/-- The map of finite pointed sets that keeps the first of two elements is the first Segal map. -/
theorem segalMorphism_eq_collapseLeft :
    HigherCat.SegalGamma.segalMorphism 2 0 = HigherCat.SegalGamma.collapseLeft 1 1 := by
  apply InducedCategory.hom_ext
  apply Pointed.Hom.ext
  funext x
  fin_cases x <;> rfl

/-- **The shear map of the proofs is the official one**, for every functor from the finite pointed
sets to simplicial sets. -/
theorem gammaShear_eq (Q : HigherCat.SegalGamma ⥤ SSet.{u}) :
    HigherCat.gammaShear Q = Published2.SegalGamma.shear Q := by
  rw [HigherCat.gammaShear, segalMorphism_eq_collapseLeft]
  rfl

end Published2.Links.SegalGamma
