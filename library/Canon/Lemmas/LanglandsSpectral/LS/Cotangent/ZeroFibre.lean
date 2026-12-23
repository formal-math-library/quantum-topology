import Canon.Lemmas.InfinityCat.LocalCospanHomogeneity
import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.InitialModels
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.LinearDeformations
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# The deformations over the zero module

A linear deformation functor has a weakly contractible fibre over the zero module, and a section
from each of its points there.

## Main results

* `LanglandsSpectral.exists_moduleSection`: sections from the zero module.
* `LanglandsSpectral.IsLinearDeformationFunctor.isWeakEquivalence_toUnit_zeroFibre`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry
open scoped SSet.modelCategoryQuillen

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {K : CommAlgCat.{u} k}
  {D : Over (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})}

/-- A point over a zero module extends to a section. -/
theorem exists_moduleSection (hD : leftFibrations D.hom)
    {Z : SimplicialObject (ModuleCat.{u} K)} (hZ : IsZero Z) (y : (moduleFibre D Z) _⦋0⦌) :
    ∃ s : Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1})) ⟶ D,
      s.left.app _ (moduleVertex Z) = (pullback.fst _ _ : _ ⟶ D.left).app _ y := by
  have : HasLiftingProperty (SSet.yonedaEquiv.symm (moduleVertex Z)) D.hom :=
    sectionArrows.leftAnodyne_vertex_of_isInitial hZ.isInitial D.hom hD
  have sq : CommSq (SSet.yonedaEquiv.symm ((pullback.fst _ _ : _ ⟶ D.left).app _ y))
      (SSet.yonedaEquiv.symm (moduleVertex Z)) D.hom (𝟙 _) :=
    ⟨by rw [SSet.yonedaEquiv_symm_comp, Category.comp_id, hom_app_fst]⟩
  refine ⟨Over.homMk sq.lift sq.fac_right, ?_⟩
  exact SSet.yonedaEquiv.symm.injective ((SSet.yonedaEquiv_symm_comp _ _).symm.trans sq.fac_left)

variable {Lm L₀ L₁ : ModuleCat.{u} K} (h : IsLinearDeformationFunctor D Lm L₀ L₁)
include h

/-- **The fibre over zero is weakly contractible.** -/
theorem IsLinearDeformationFunctor.isWeakEquivalence_toUnit_zeroFibre {V : ModuleCat.{u} K}
    (hV : IsZero V) :
    HigherCat.IsWeakEquivalence (toUnit (moduleFibre D ((Functor.const _).obj V))) := by
  obtain ⟨φ, -⟩ := h.componentsZero
  have hhom : ∀ L : ModuleCat.{u} K, Subsingleton (L ⟶ V) := fun _ => ⟨fun a b => hV.eq_of_tgt a b⟩
  have := hhom L₀
  have := (φ V).symm.subsingleton
  obtain ⟨y, -⟩ := π₀.mk_surjective (φ V 0)
  obtain ⟨s, -⟩ := exists_moduleSection h.leftFibration (Functor.isZero _ fun _ => hV) y
  obtain ⟨ψ, -⟩ := h.componentsLoops s
  have := hhom Lm
  have hP := (ψ V).symm.subsingleton
  have hid : leftFibrations (Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) :
      SSet.{u + 1}))).hom := (SSet.leftHornInclusions.rlp).id_mem _
  let b := moduleVertex ((Functor.const SimplexCategoryᵒᵖ).obj V)
  have := kanComplex_fibre_of_leftFibration h.leftFibration b
  have := kanComplex_fibre_of_leftFibration
    (pathFibreProduct.leftFibrations_hom s s hid hid h.leftFibration) b
  have hloops : HigherCat.IsWeakEquivalence
      (toUnit (moduleFibre (pathFibreProduct s s) ((Functor.const _).obj V))) := by
    obtain ⟨z, -⟩ := π₀.mk_surjective (ψ V 0)
    exact HigherCat.isWeakEquivalence_toUnit_of_connected_of_loops (SSet.const z)
      (h.discreteLoops s V _)
  have he := (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso
    (pathFibreProduct.toFibreHoPullback s s b))).1 hloops
  -- the fibre of the identity is the point
  have : IsIso (pullback.snd (Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) :
      SSet.{u + 1}))).hom (SSet.const (X := Δ[0]) b)) :=
    inferInstanceAs (IsIso (pullback.snd (𝟙 _) _))
  let x : Δ[0] ⟶ moduleFibre D ((Functor.const _).obj V) :=
    inv (pullback.snd (Over.mk (𝟙 (nerve (SimplicialObject (ModuleCat.{u} K)) :
      SSet.{u + 1}))).hom (SSet.const (X := Δ[0]) b)) ≫
        SSet.pullbackFibreMap s.left (Over.w s) (SSet.const (X := Δ[0]) b)
  have := kanComplex_fibre_of_leftFibration hid b
  have := HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  refine HigherCat.isWeakEquivalence_toUnit_of_connected_of_loops x ?_
  refine (HigherCat.isWeakEquivalence_toUnit_iff
    (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_of_isIso (pullback.snd (Over.mk (𝟙 (nerve
        (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}))).hom (SSet.const (X := Δ[0]) b)))
      (HigherCat.isWeakEquivalence_of_isIso (pullback.snd (Over.mk (𝟙 (nerve
        (SimplicialObject (ModuleCat.{u} K)) : SSet.{u + 1}))).hom (SSet.const (X := Δ[0]) b)))
      (HigherCat.isWeakEquivalence_id _) ?_ ?_)).1 he
  all_goals simp [x]

end LanglandsSpectral

end
