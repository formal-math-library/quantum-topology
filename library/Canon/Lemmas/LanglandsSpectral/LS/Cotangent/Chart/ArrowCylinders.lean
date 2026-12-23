import Canon.Lemmas.InfinityCat.ArrowFamily
import Canon.Lemmas.InfinityCat.ModuleUnit.NerveSquare
import Canon.Lemmas.InfinityCat.NerveLiftComponents

/-!
# Cylinders of families of arrows

The cylinder of a family of arrows determines the family, follows it along a functor, and is
constant for a constant family.

## Main results

* `LanglandsSpectral.nerveArrowCylinder_injective`, `LanglandsSpectral.nerveArrowCylinder_comp`,
  `LanglandsSpectral.nerveArrowCylinder_const`,
  `LanglandsSpectral.nerveMap_comp_nerveArrowCylinder`.
-/

universe w v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace LanglandsSpectral

open InfinityCat

variable {D D' J : Type (max v w)} [Category.{v} D] [Category.{v} D'] [Category.{v} J]
  {Z : SSet.{max v w}}

/-- Maps of arrows with the same components between equal arrows are equal. -/
theorem arrow_hom_heq {a b a' b' : Arrow D} {f : a ⟶ b} {g : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (hl : HEq f.left g.left) (hr : HEq f.right g.right) : HEq f g := by
  subst ha hb
  exact heq_of_eq (Arrow.hom_ext _ _ (eq_of_heq hl) (eq_of_heq hr))

/-- **A family of arrows is determined by its cylinder.** -/
theorem nerveArrowCylinder_injective {M M' : Z ⟶ nerve (Arrow D)}
    (h : nerveArrowCylinder M = nerveArrowCylinder M') : M = M' := by
  have hl : M ≫ nerveMap Arrow.leftFunc = M' ≫ nerveMap Arrow.leftFunc := by
    rw [← ι₀_nerveArrowCylinder, h, ι₀_nerveArrowCylinder]
  have hr : M ≫ nerveMap Arrow.rightFunc = M' ≫ nerveMap Arrow.rightFunc := by
    rw [← ι₁_nerveArrowCylinder, h, ι₁_nerveArrowCylinder]
  have hz : ∀ z : Z _⦋0⦌, nerveEquiv (M.app _ z) = nerveEquiv (M'.app _ z) := fun z => by
    have e := arrowCylinder_component M z
    rw [h, arrowCylinder_component] at e
    exact (congrArg ComposableArrows.arrowEquiv e).symm
  refine hom_ext_of_app_one fun e => ?_
  have h₀ : (M.app _ e).obj' 0 = (M'.app _ e).obj' 0 := by
    have := hz (Z.δ 1 e)
    rwa [δ_naturality_apply, δ_naturality_apply] at this
  have h₁ : (M.app _ e).obj' 1 = (M'.app _ e).obj' 1 := by
    have := hz (Z.δ 0 e)
    rwa [δ_naturality_apply, δ_naturality_apply] at this
  have el := congrArg (fun φ : Z ⟶ nerve D => (φ.app _ e)) hl
  have er := congrArg (fun φ : Z ⟶ nerve D => (φ.app _ e)) hr
  refine ComposableArrows.ext₁ h₀ h₁ (eq_of_heq ?_)
  refine HEq.trans ?_ ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm
  refine arrow_hom_heq h₀ h₁ ?_ ?_
  · exact congr_arg_heq Comma.hom (congrArg ComposableArrows.arrowEquiv el)
  · exact congr_arg_heq Comma.hom (congrArg ComposableArrows.arrowEquiv er)

/-- The cylinder of a family followed by a functor. -/
theorem nerveArrowCylinder_comp (M : Z ⟶ nerve (Arrow D)) (r : D ⥤ D') :
    nerveArrowCylinder M ≫ nerveMap r =
      nerveArrowCylinder (M ≫ nerveMap r.mapArrow) := by
  rw [nerveArrowCylinder, nerveArrowCylinder, Category.assoc, nerveHomotopy_whiskerRight,
    comp_whiskerRight, Category.assoc, nerveMap_whiskerRight_nerveHomotopy]
  exact congrArg (M ▷ Δ[1] ≫ ·) (nerveHomotopy_congr rfl rfl fun _ => HEq.rfl)

/-- The cylinder of a family given by a transformation. -/
theorem nerveMap_comp_nerveArrowCylinder (F : J ⥤ Arrow D) :
    nerveArrowCylinder (nerveMap F) =
      nerveHomotopy (Functor.whiskerLeft F Arrow.leftToRight) :=
  nerveMap_whiskerRight_nerveHomotopy F _

/-- The cylinder of a constant family. -/
theorem nerveArrowCylinder_const {a b : D} (h : a ⟶ b) :
    nerveArrowCylinder (SSet.const (X := Z) (Y := nerve (Arrow D))
        (nerveEquiv.symm (Arrow.mk h))) =
      snd Z Δ[1] ≫ arrowMap h := by
  have e : (SSet.const (X := Z) (Y := nerve (Arrow D)) (nerveEquiv.symm (Arrow.mk h))) ▷ Δ[1] =
      snd Z Δ[1] ≫ lift (SSet.const (nerveEquiv.symm (Arrow.mk h))) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp)
    simp only [whiskerRight_fst, Category.assoc, lift_fst]
    exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
  rw [nerveArrowCylinder, e, Category.assoc]
  refine congrArg (snd Z Δ[1] ≫ ·) (SSet.yonedaEquiv.injective ?_)
  rw [component_nerveHomotopy]
  exact (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := nerve D)) (ComposableArrows.mk₁ h)).symm

end LanglandsSpectral
