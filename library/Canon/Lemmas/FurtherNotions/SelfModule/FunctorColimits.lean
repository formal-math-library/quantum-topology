import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.FurtherNotions.SelfModule.Presentable
import Canon.Lemmas.FurtherNotions.SelfModule.PresentableRestriction
import Canon.Lemmas.FurtherNotions.SelfModule.UnitAction

/-!
# Symmetric monoidal functors whose modules are presentable

A symmetric monoidal functor `f : V ⟶ C` makes `C` a module over `V`.  If this is a module in
presentable infinity-categories, so that the action preserves small colimits in each variable, then
`f` preserves small colimits: it sends an object to its action on the unit of `C`.

See more: Lurie, *Higher algebra*, Section 4.8.4.

## Main results

* `FurtherNotions.preservesSmallColimits_of_functorModule`
* `FurtherNotions.isPresentableStable_functorModule_iff`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

/-- A symmetric monoidal functor that makes its target a module in presentable infinity-categories
preserves small colimits: it sends `V` to the action of `V` on the unit. -/
theorem preservesSmallColimits_of_functorModule {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    {C : SymmetricMonoidalInfinityCategory.{u}} {f : V ⟶ C.total}
    (hf : IsSymMonFunctor q C.proj f)
    (h : IsPresentableCommutativeModule.{w} q (functorModule.toBase C.proj f)
      (functorModule.toAlgebra C.proj f)) :
    SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NFin.pt 1)) := by
  obtain ⟨hm, -⟩ := id h
  have hq := hm.isSymmetricMonoidal
  have hs := hm.isCoCartesianFibration
  have hC := C.isSymmetricMonoidal
  have := hs.1
  have := hC.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre C.proj (NFin.pt 1)
  let P : (fibre (functorModule.toBase C.proj f) (NMarked.pt 1) : SSet.{u}) ⟶ underlying q :=
    fibreMapOver NMarked.collapse (functorModule.toAlgebra C.proj f) hm.comp_eq (NMarked.pt 1)
  obtain ⟨F, hF, -, -, G, hG, -⟩ := hm.segal 1
  obtain ⟨D, hD⟩ : ∃ D : (fibre (functorModule.toBase C.proj f) (NMarked.pt 1) : SSet.{u}) ⟶
      fibre (functorModule.toBase C.proj f) (NMarked.pt 0), _ :=
    hs.exists_isAssociatedFunctor (nerve.edgeMk (fun _ => MarkedPos.marked () :
      MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0))
  have hDT : AreNaturallyEquivalent D (lift P F ≫ G ≫ D) := by
    have := hG.comp_right D
    rwa [Category.id_comp, Category.assoc] at this
  obtain ⟨⟨_, hp⟩, hT⟩ :=
    (isPresentableCommutativeModule_iff hm (P := P) (Subcomplex.lift_ι _ _)).1 h
  have hE := isEquivalence_functorModuleFamily_zero hq hC hf
  obtain ⟨m, hm'⟩ := exists_action_unit hm hf (CatTransfer.isEquivalenceOver_refl _)
    (Category.id_comp _) (P := P) (Subcomplex.lift_ι _ _)
  exact preservesSmallColimits_of_areNaturallyEquivalent
    (fun _ hK => (hE.isPresentable_iff.1 hp).hasColimitsOfShape hK)
    (PresentableObj.preservesSmallColimits_comp ((hT F D (G ≫ D) hF hD hDT).1 m)
      hE.preservesSmallColimits) (hm' F D (G ≫ D) hF hD hDT)

/-- **When a symmetric monoidal functor makes its target a stable module** in presentable
infinity-categories: the target is stable and the functor preserves small colimits. -/
theorem isPresentableStable_functorModule_iff {V : SSet.{u}} {q : V ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : C.IsPresentablySymmetricMonoidal.{w}) {f : V ⟶ C.total}
    (hf : IsSymMonFunctor q C.proj f) :
    (IsPresentableCommutativeModule.{w} q (functorModule.toBase C.proj f)
        (functorModule.toAlgebra C.proj f) ∧
      IsStableCategory (fibre (functorModule.toBase C.proj f) (NMarked.pt 0) : SSet.{u})) ↔
    IsStableCategory (underlying C.proj : SSet.{u}) ∧
      SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NFin.pt 1)) := by
  have hE := isEquivalence_functorModuleFamily_zero hq C.isSymmetricMonoidal hf
  have := hE.1
  have := hE.2.1
  constructor
  · rintro ⟨hM, hst⟩
    exact ⟨isStableCategory_of_isEquivalence hE hst, preservesSmallColimits_of_functorModule hf hM⟩
  · rintro ⟨hst, hc⟩
    obtain ⟨-, -, S', h₁, h₂⟩ := hE
    exact ⟨isPresentableCommutativeModule_restrictAlong
      ((isPresentableCommutativeModule_selfModule_iff _).2 hC) hq hf hc,
      isStableCategory_of_isEquivalence ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩ hst⟩

end FurtherNotions
