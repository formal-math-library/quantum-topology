/-
Preservation of one colimit of a diagram and of all of them.
-/
import Canon.Lemmas.InfinityCat.Monadicity.OppositeCones
import Canon.Lemmas.InfinityCat.Monadicity.SplitAbsolute

/-!
# Preservation does not depend on the cone

Between quasicategories a functor that carries one colimit of a diagram to a colimit carries each
one to a colimit, and so for limits.

## Main results

* `InfinityCat.mapsToColimit_of_mapsToColimit`
* `InfinityCat.mapsToLimit_of_mapsToLimit`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet.LeftExactCone

namespace InfinityCat

variable {K X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]

/-- A functor that carries one colimit of a diagram to a colimit carries each one to a colimit. -/
theorem mapsToColimit_of_mapsToColimit {G : X ⟶ Y} {W : K ⟶ X} {c c' : (coconeSpace W) _⦋0⦌}
    (hc : SSet.IsColimitCocone c) (hG : SSet.MapsToColimit G c) (hc' : SSet.IsColimitCocone c') :
    SSet.MapsToColimit G c' := by
  have hG' := isColimitCocone_of_sset ((mapsToColimit_iff G c).1 hG)
  rw [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap] at hG'
  refine (mapsToColimit_iff G c').2 (IsColimitCocone.sset ?_)
  rw [coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap]
  exact (isColimitCocone_of_sset hc).comp_of_comp hG'
    ((ι₀_coconeCylinder c').trans (ι₀_coconeCylinder c).symm) (isColimitCocone_of_sset hc')

/-- A functor that carries one limit of a diagram to a limit carries each one to a limit. -/
theorem mapsToLimit_of_mapsToLimit {F : X ⟶ Y} {V : K ⟶ X} {c c' : ConeOver V}
    (hc : IsLimitOfDiagram V c) (hF : MapsToLimit F c) (hc' : IsLimitOfDiagram V c') :
    MapsToLimit F c' := by
  have : Quasicategory X.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory Y.op := SSet.JoyalHorn.quasicategory_op
  exact (mapsToLimit_iff_mapsToColimit_opposite F V c').2 (mapsToColimit_of_mapsToColimit
    ((isLimitCone_iff_isColimitCocone_coneOpIso _ V c).1 hc)
    ((mapsToLimit_iff_mapsToColimit_opposite F V c).1 hF)
    ((isLimitCone_iff_isColimitCocone_coneOpIso _ V c').1 hc'))

end InfinityCat
