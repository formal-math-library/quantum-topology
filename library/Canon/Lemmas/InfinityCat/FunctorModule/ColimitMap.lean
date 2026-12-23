import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.FunctorModule.ActionColimits
import Canon.Lemmas.InfinityCat.FunctorModule.Map

/-!
# Colimit-preserving symmetric monoidal functors as linear functors

A symmetric monoidal functor `h : B ⟶ T` under `V` is, read on the underlying infinity-categories
of the modules `B` and `T` over `V`, the functor `h`.  So it is a colimit-preserving linear functor
when `h` preserves small colimits.

See more: Lurie, *Higher algebra*, Sections 4.5.1 and 4.8.4.

## Main results

* `InfinityCat.functorModule.fibreMap_map_family`
* `InfinityCat.functorModule.isCocontinuousModuleFunctor_map_comp`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherNotions

namespace InfinityCat.functorModule

variable {V B T : SSet.{u}} {q : V ⟶ NFin.{u}} {qB : B ⟶ NFin.{u}} {qT : T ⟶ NFin.{u}}
  {fB : V ⟶ B} {fT : V ⟶ T} {h : B ⟶ T} (hh : IsSymMonFunctor qB qT h) (e : fB ≫ h = fT)

/-- On the families of objects the map of modules is the functor. -/
theorem fibreMap_map_family (n : ℕ) :
    fibreMap (map hh e) (map_toBase hh e) (NMarked.pt n) ≫ functorModuleFamily qT fT n =
      functorModuleFamily qB fB n ≫ fibreMap h hh.1 (NFin.pt (n + 1)) := by
  refine (cancel_mono (fibre qT _).ι).1 ?_
  have e₁ : ∀ {X : SSet.{u}} {qX : X ⟶ NFin.{u}} {fX : V ⟶ X},
      functorModuleFamily qX fX n ≫ (fibre qX (NFin.pt (n + 1))).ι =
        (fibre (toBase qX fX) (NMarked.pt n)).ι ≫ pullback.fst _ _ ≫
          selfModule.arrow qX ≫ arrowEnd X 0 := by
    intro X qX fX
    refine (Category.assoc _ _ _).trans ((congrArg (fibreMap (pullback.fst _ _) rfl _ ≫ ·)
      (TransformationArrows.fibreStart_ι (p := qX) (α := MarkedFin.forgetMarked) _ _
        (ComposableArrows.ext₀ rfl))).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ selfModule.arrow qX ≫ arrowEnd X 0)
      (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _))
  have e₂ : fibreMap h hh.1 (NFin.pt (n + 1)) ≫ (fibre qT (NFin.pt (n + 1))).ι =
    (fibre qB _).ι ≫ h := Subcomplex.lift_ι _ _
  have e₃ : fibreMap (map hh e) (map_toBase hh e) (NMarked.pt n) ≫ (fibre _ _).ι =
    (fibre _ _).ι ≫ map hh e := Subcomplex.lift_ι _ _
  rw [Category.assoc, e₁, Category.assoc, e₂, reassoc_of% e₁, reassoc_of% e₃]
  simp only [map, pullback.lift_fst_assoc, Category.assoc, selfModule.map_arrow_assoc,
    map_arrowEnd]

/-- **A colimit-preserving symmetric monoidal functor under `V` is a colimit-preserving linear
functor of modules.** -/
theorem isCocontinuousModuleFunctor_map_comp {W : SSet.{u}} (t : V ⟶ W) (hV : IsSymmetricMonoidal q)
    (hB : IsSymmetricMonoidal qB) (hT : IsSymmetricMonoidal qT) (hfB : IsSymMonFunctor q qB fB)
    (hfT : IsSymMonFunctor q qT fT)
    (hh₁ : SSet.PreservesSmallColimits.{w} (fibreMap h hh.1 (NFin.pt.{u} 1))) :
    IsCocontinuousModuleFunctor.{w} (toBase qB fB) (toAlgebra qB fB ≫ t) (toBase qT fT)
      (toAlgebra qT fT ≫ t) (map hh e) := by
  refine ⟨map_toAlgebra_assoc hh e t, map_toBase hh e,
    fun x hx => isCoCartesianEdge_map hh e hV hB hT hfB hfT hx, ?_⟩
  have hB' := isEquivalence_functorModuleFamily_zero hV hB hfB
  have hT' := isEquivalence_functorModuleFamily_zero hV hT hfT
  have := hB'.1
  have := hT'.1
  have := hT'.2.1
  refine preservesSmallColimits_of_comp_isEquivalence hT' ?_
  rw [fibreMap_map_family]
  exact PresentableObj.preservesSmallColimits_comp hB'.preservesSmallColimits hh₁

end InfinityCat.functorModule
