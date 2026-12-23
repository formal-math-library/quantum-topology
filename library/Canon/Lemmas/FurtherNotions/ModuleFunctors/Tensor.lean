import Canon.InfinityCat.ModuleTensorProduct
import Canon.Lemmas.InfinityCat.CommutativeModules.UnderlyingColimits
import Canon.Lemmas.InfinityCat.ModuleUnit.FreeLinearFunctor
import Canon.Lemmas.FurtherNotions.SelfModule.Presentable

/-!
# Tensoring with an object of a module

For an object `x` of a module in presentable infinity-categories over a symmetric monoidal
infinity-category `q`, the functor `a ↦ a ⊗ x` is a colimit-preserving functor of modules from `q`
to the module (Lurie, *Higher algebra*, Section 4.6.2).

## Main results

* `FurtherNotions.exists_isCocontinuousModuleFunctor_tensor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FurtherNotions

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- **Tensoring with an object `x` of a module in presentable infinity-categories is a
colimit-preserving functor of modules.**  The action is given as a functor `T` of an object of `q`
and one of the module, and an object of `q` over itself as the source `S` of an edge. -/
theorem exists_isCocontinuousModuleFunctor_tensor (hM : IsPresentableCommutativeModule.{w} q s r)
    {P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q}
    (hP : P ≫ (underlying q).ι = (fibre s (NMarked.pt 1)).ι ≫ r)
    {F D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
    (hF : IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) F)
    (hD : IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
      MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D)
    {T : (underlying q : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
    (hT : AreNaturallyEquivalent D (lift P F ≫ T))
    {S : (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u}) ⟶ underlying q}
    (hS : S ≫ (underlying q).ι =
      (fibre (selfModule.toBase q) (NMarked.pt 0)).ι ≫ selfModule.arrow q ≫ arrowEnd V 0)
    (x : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌) :
    ∃ (Φ : selfModule q ⟶ M) (hΦ : IsCocontinuousModuleFunctor.{w} (selfModule.toBase q)
        (selfModule.toAlgebra q) s r Φ),
      AreNaturallyEquivalent (fibreMap Φ hΦ.2.1 (NMarked.pt 0))
        (S ≫ lift (𝟙 _) (SSet.const x) ≫ T) := by
  obtain ⟨Φ, hΦ, hΦr, hΦc, L, hL, hLF, hLD⟩ := hM.1.exists_freeLinearFunctor x
  have hLP : L ≫ P = S := by
    rw [← cancel_mono (underlying q).ι, Category.assoc, hP, hL, hS]
  have hc := hM.1.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have := hM.1.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have e : AreNaturallyEquivalent (fibreMap Φ hΦ (NMarked.pt 0))
      (S ≫ lift (𝟙 _) (SSet.const x) ≫ T) := by
    refine (hLD hD).symm.trans ((hT.comp_left L).trans ?_)
    rw [comp_lift_assoc, comp_lift_assoc, hLP, Category.comp_id, comp_const]
    exact ((areNaturallyEquivalent_refl S).prod_lift (hLF hF)).comp_right T
  refine ⟨Φ, ⟨hΦr, hΦ, hΦc, ?_⟩, e⟩
  have hTc := ((isPresentableCommutativeModule_iff hM.1 hP).1 hM).2 F D T hF hD hT
  obtain ⟨S', hSe, hS'⟩ : ∃ S' : (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u}) ⟶
    underlying q, _ := exists_isEquivalence_sources hc 0
  obtain rfl : S' = S := (cancel_mono (underlying q).ι).1 (hS'.trans hS.symm)
  have := hSe.1
  refine preservesSmallColimits_of_areNaturallyEquivalent
    (fun K hK => hM.hasColimitsOfShape_fibre hK) ?_ e.symm
  exact PresentableObj.preservesSmallColimits_comp hSe.preservesSmallColimits (hTc.1 x)

end FurtherNotions
