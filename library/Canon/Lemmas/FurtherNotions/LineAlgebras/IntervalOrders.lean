/-
The families of intervals of the line and their components.
-/
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.FurtherNotions.LineAlgebras.BoxOrders

/-!
# The components of the intervals of the line

The components of a family of intervals, as a family of disks of the line, are the intervals.  So
the orders of the components restrict to those of the intervals, and the inclusion of the components
to the identity.

## Main definitions and results

* `FurtherNotions.LineAlgebras.intervals`: the families of intervals among the families of disks.
* `FurtherNotions.LineAlgebras.intervalsOrders`: the order of the intervals.
* `FurtherNotions.LineAlgebras.componentsMap`: the components of families of disks.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Set InfinityCat
open FactorizationHomology FactorizationHomology.IntervalOp

noncomputable section

namespace FurtherNotions.LineAlgebras

/-- The nerve of the families of intervals of the line, in every universe. -/
abbrev intervalFamilies : SSet.{u} :=
  SSet.uliftFunctor.{u, 0}.obj (nerve IntervalFam)

/-- The families of boxes among the families of intervals. -/
def boxesToIntervals : boxTuples.{u} 1 ⟶ intervalFamilies.{u} :=
  SSet.uliftFunctor.{u, 0}.map (nerveMap boxIntervals)

/-- The order of the intervals, with values in the associative ∞-operad. -/
def intervalsOrders : intervalFamilies.{u} ⟶ assNerve.{u} :=
  SSet.uliftFunctor.{u, 0}.map (nerveMap orders)

/-- The families of intervals among the families of disks. -/
def intervals : intervalFamilies.{u + 1} ⟶ (IntervalOp.{u} (univ : Set ℝ)).1 where
  app _ := ↾fun x => (x.down ⋙ inclusion :)
  naturality _ _ _ := rfl

/-- The components of families of disks. -/
def componentsMap : (IntervalOp.{u} (univ : Set ℝ)).1 ⟶ intervalFamilies.{u + 1} where
  app _ := ↾fun x => ULift.up (x ⋙ components)
  naturality _ _ _ := rfl

/-- The components of a family of intervals are its members. -/
theorem intervals_comp_componentsMap : intervals.{u} ≫ componentsMap = 𝟙 _ := by
  ext m x
  exact congrArg (fun F => ULift.up (x.down ⋙ F)) inclusion_comp_components

/-- The edge of an equality of objects is degenerate. -/
theorem mk₁_eqToHom {D : Type*} [Category* D] {X Y : D} (h : X = Y) :
    ComposableArrows.mk₁ (eqToHom h) = ComposableArrows.mk₁ (𝟙 Y) := by
  subst h
  rfl

/-- The inclusion of the components is the identity for families of intervals. -/
theorem intervals_whiskerRight_nerveHomotopy_counit :
    intervals.{u} ▷ Δ[1] ≫ nerveHomotopy counit = fst _ _ ≫ intervals := by
  refine cylinder_hom_ext ?_ ?_ fun x => ?_
  · refine Eq.trans ((congrArg (intervals.{u} ≫ ·) (ι₀_nerveHomotopy counit)).trans ?_)
      (ι₀_fst_assoc _ intervals).symm
    exact congrArg (· ≫ intervals) intervals_comp_componentsMap
  · exact Eq.trans ((congrArg (intervals.{u} ≫ ·) (ι₁_nerveHomotopy counit)).trans rfl)
      (ι₁_fst_assoc _ intervals).symm
  · obtain ⟨x⟩ := x
    obtain ⟨S, rfl⟩ := nerveEquiv.symm.surjective x
    refine (component_eq_app_σ (nerveHomotopy counit.{u})
      (nerveEquiv.symm (inclusion.obj S))).symm.trans ((component_nerveHomotopy counit _).trans ?_)
    refine (congrArg ComposableArrows.mk₁ (ofComponents_toFam S)).trans
      ((mk₁_eqToHom _).trans (ComposableArrows.ext₁ rfl rfl ?_))
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end FurtherNotions.LineAlgebras

end
