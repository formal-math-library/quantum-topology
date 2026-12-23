import Canon.InfinityCat.DerivedCategory
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.Quasicategory
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# The derived infinity-category is a quasicategory
-/

universe v u

open CategoryTheory SSet

namespace InfinityCat

/-- The derived infinity-category of an abelian category is a quasicategory. -/
instance quasicategory_derivedInfinityCategory (A : Type u) [Category.{v} A] [Abelian A] :
    Quasicategory (derivedInfinityCategory A) :=
  quasicategory_fullSubcomplex _

end InfinityCat
