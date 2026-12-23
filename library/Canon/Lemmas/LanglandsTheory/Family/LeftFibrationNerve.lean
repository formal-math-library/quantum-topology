import Canon.Lemmas.InfinityCat.CatTransfer.SectionSpace
import Canon.Lemmas.InfinityCat.HomotopyIndex
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationPrestack

/-!
# Functors whose map of nerves is a left fibration

Such a functor is cofibred in groupoids: maps out of images lift, and every morphism of the
source factors the others over its image uniquely.  Transport of objects asks for these two
properties.

## Main results

* `LanglandsTheory.exists_isHomLift_of_leftFibrations`
* `LanglandsTheory.existsUnique_factor_of_leftFibrations`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

namespace LanglandsTheory

variable {C D : Type (u + 1)} [Category.{u} C] [Category.{u} D] {q : C ⥤ D}
  (hq : SSet.leftFibrations (nerveMap q))

include hq in
/-- Maps out of images lift. -/
theorem exists_isHomLift_of_leftFibrations (a : C) {d : D} (f : q.obj a ⟶ d) :
    ∃ (b : C) (φ : a ⟶ b), q.IsHomLift f φ := by
  let H : (Δ[0] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ nerve D :=
    snd _ _ ≫ SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f)
  have h₀ : SSet.yonedaEquiv.symm (nerveEquiv.symm a) ≫ nerveMap q = ι₀ ≫ H := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans ((SSet.yonedaEquiv_symm_zero _).trans ?_)
    refine Eq.trans ?_ (ι₀_snd_assoc _ _).symm
    rw [SSet.const_comp]
    refine congrArg SSet.const (Eq.trans ?_ (yonedaEquiv_symm_app_zero _).symm)
    exact ComposableArrows.ext₀ rfl
  obtain ⟨L, hL, hL₀⟩ := LanglandsSpectral.exists_lift_ι₀ hq _ H h₀
  let l : (Δ[1] : SSet.{u + 1}) ⟶ nerve C :=
    lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ L
  have hl : l ≫ nerveMap q = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) := by
    rw [Category.assoc, hL, lift_snd_assoc, Category.id_comp]
  obtain ⟨x, b, φ, hφ⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv l)
  have hx : x = a := by
    have e₀ : (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
        (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) ≫ l = SSet.yonedaEquiv.symm (nerveEquiv.symm a) := by
      rw [← hL₀, ← Category.assoc, comp_lift]
      refine congrArg (· ≫ L) ?_
      exact CartesianMonoidalCategory.hom_ext _ _
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
    have e₁ := (δ_one_yonedaEquiv l).trans ((congrArg SSet.yonedaEquiv e₀).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv _))
    rw [hφ] at e₁
    exact congrArg ComposableArrows.left e₁
  subst hx
  refine ⟨b, φ, isHomLift_of_arrowMk_eq (ComposableArrows.arrowEquiv.symm.injective ?_)⟩
  have e₂ := (SSet.yonedaEquiv_comp l _).symm.trans ((congrArg SSet.yonedaEquiv hl).trans
    (Equiv.apply_symm_apply SSet.yonedaEquiv _))
  rw [hφ] at e₂
  refine Eq.trans ?_ e₂
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

include hq in
/-- Every morphism of the source factors the others over its image uniquely. -/
theorem existsUnique_factor_of_leftFibrations {a b c : C} (φ : a ⟶ b) (g : a ⟶ c)
    (w : q.obj b ⟶ q.obj c) (hw : q.map φ ≫ w = q.map g) :
    ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g :=
  (isCoCartesianEdge_nerveMap_mk₁_iff q φ).1
    (CatTransfer.isCoCartesianEdge_of_leftFibrations hq _) g w hw

end LanglandsTheory
