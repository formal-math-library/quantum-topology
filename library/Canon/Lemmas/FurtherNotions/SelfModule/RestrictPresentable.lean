import Canon.Lemmas.InfinityCat.BilinearDomain.Bilinear
import Canon.Lemmas.FurtherNotions.SelfModule.FunctorModule
import Canon.Lemmas.FurtherNotions.SelfModule.Presentable

/-!
# Restriction of modules in presentable infinity-categories

A module in presentable infinity-categories restricts, along a symmetric monoidal functor that
preserves small colimits, to a module in presentable infinity-categories.  So such a functor to a
presentably symmetric monoidal infinity-category makes its target a module in presentable
infinity-categories over its source.

See more: Lurie, *Higher algebra*, Sections 4.5.1 and 4.8.1.

## Main results

* `FurtherNotions.isPresentableCommutativeModule_restrictAlong`
* `FurtherNotions.isPresentableCommutativeModule_functorModule`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V W M : SSet.{u}} {q : V ⟶ NFin.{u}} {qW : W ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}
  {r : M ⟶ V} {f : W ⟶ V}

/-- **Restriction of modules in presentable infinity-categories** along a symmetric monoidal
functor that preserves small colimits. -/
theorem isPresentableCommutativeModule_restrictAlong
    (h : IsPresentableCommutativeModule.{w} q s r) (hW : IsSymmetricMonoidal qW)
    (hF : IsSymMonFunctor qW q f)
    (hf : SSet.PreservesSmallColimits.{w} (fibreMap f hF.1 (NFin.pt 1))) :
    IsPresentableCommutativeModule.{w} qW (pullback.fst r f ≫ s) (pullback.snd r f) := by
  obtain ⟨hm, -⟩ := id h
  have hm' := isCommutativeModule_restrictAlong hm hW hF
  have hs := hm.isCoCartesianFibration
  have hs' := hm'.isCoCartesianFibration
  have := hs.1
  have := hs'.1
  have := hm.isSymmetricMonoidal.isCoCartesianFibration.1
  have := hW.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre (pullback.fst r f ≫ s) (NMarked.pt.{u} (ι := Unit) m)
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (underlying qW : SSet.{u}) := quasicategory_fibre _ _
  let P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q :=
    fibreMapOver NMarked.collapse r hm.comp_eq (NMarked.pt 1)
  let P' : (fibre (pullback.fst r f ≫ s) (NMarked.pt 1) : SSet.{u}) ⟶ underlying qW :=
    fibreMapOver NMarked.collapse (pullback.snd r f) hm'.comp_eq (NMarked.pt 1)
  let f₁ : (underlying qW : SSet.{u}) ⟶ underlying q := fibreMap f hF.1 (NFin.pt 1)
  let E := fun n => fibreMap (pullback.fst r f) (q := s) rfl (NMarked.pt.{u} (ι := Unit) n)
  have hE : IsEquivalence (E 0) := isEquivalence_fibreMap_restrictAlong hm hW hF
  rw [isPresentableCommutativeModule_iff hm (P := P) (Subcomplex.lift_ι _ _)] at h
  rw [isPresentableCommutativeModule_iff hm' (P := P') (Subcomplex.lift_ι _ _)]
  obtain ⟨⟨_, hp⟩, hT⟩ := h
  refine ⟨⟨inferInstance, hE.isPresentable_iff.2 hp⟩, fun F' D' T' hF' hD' hDT' => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0), _ :=
    hs.exists_isAssociatedFunctor (nerve.edgeMk (fun _ => MarkedPos.marked () :
      MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0))
  obtain ⟨F, hF₁, hL⟩ := hm.segal 1
  obtain ⟨F₂, hF₂, hL'⟩ := hm'.segal 1
  have hPF' : IsEquivalence (lift P' F') := by
    have := hL'.2.1
    exact hL'.of_areNaturallyEquivalent ((areNaturallyEquivalent_refl _).prod_lift
      (IsAssociatedFunctor.areNaturallyEquivalent hs' rfl hF₂ hF'))
  -- the action functor of the module
  obtain ⟨-, -, G, hG, -⟩ := id hL
  let T : (underlying q : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) ⟶
    fibre s (NMarked.pt 0) := G ≫ D
  have hDT : AreNaturallyEquivalent D (lift P F ≫ T) := by
    have := hG.comp_right D
    rwa [Category.id_comp, Category.assoc] at this
  have hTc := hT F D T hF₁ hD hDT
  have hP : P' ≫ f₁ = E 1 ≫ P := by
    refine (cancel_mono (underlying q).ι).1 ?_
    have e₁ : f₁ ≫ (underlying q).ι = (underlying qW).ι ≫ f := Subcomplex.lift_ι _ _
    have e₂ : P' ≫ (underlying qW).ι = (fibre _ _).ι ≫ pullback.snd r f := Subcomplex.lift_ι _ _
    have e₃ : P ≫ (underlying q).ι = (fibre _ _).ι ≫ r := Subcomplex.lift_ι _ _
    have e₄ : E 1 ≫ (fibre _ _).ι = (fibre _ _).ι ≫ pullback.fst r f := Subcomplex.lift_ι _ _
    rw [Category.assoc, e₁, reassoc_of% e₂, Category.assoc, e₃, reassoc_of% e₄, pullback.condition]
  have h₁ : AreNaturallyEquivalent (D' ≫ E 0) (E 1 ≫ D) :=
    areNaturallyEquivalent_restrictAlong hm hW hF hD' hD
  have h₂ : AreNaturallyEquivalent (F' ≫ E 0) (E 1 ≫ F) :=
    areNaturallyEquivalent_restrictAlong hm hW hF hF' hF₁
  refine preservesColimitsInEachVariable_of_isEquivalence
    (fun K hK => hp.hasColimitsOfShape hK)
    (hTc.whiskerRight_comp hf)
    (isEquivalence_of_isIso (𝟙 (underlying qW : SSet.{u}))) hE hE (hPF'.cancel_left ?_)
  have e₁ : AreNaturallyEquivalent (lift P' F' ≫ T' ≫ E 0) (E 1 ≫ lift P F ≫ T) := by
    rw [← Category.assoc]
    exact ((hDT'.comp_right (E 0)).symm.trans h₁).trans (hDT.comp_left (E 1))
  refine e₁.trans ?_
  have e₂ : lift P' F' ≫ (𝟙 (underlying qW : SSet.{u}) ⊗ₘ E 0) ≫
      f₁ ▷ (fibre s (NMarked.pt 0) : SSet.{u}) ≫ T = lift (E 1 ≫ P) (F' ≫ E 0) ≫ T := by
    rw [lift_map_assoc, lift_whiskerRight_assoc, Category.comp_id, hP]
  rw [e₂, ← Category.assoc, comp_lift]
  exact ((areNaturallyEquivalent_refl _).prod_lift h₂.symm).comp_right T

/-- **A colimit-preserving symmetric monoidal functor makes a presentably symmetric monoidal
infinity-category a module in presentable infinity-categories.** -/
theorem isPresentableCommutativeModule_functorModule {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : C.IsPresentablySymmetricMonoidal.{w}) (hW : IsSymmetricMonoidal qW)
    {f : W ⟶ C.total} (hF : IsSymMonFunctor qW C.proj f)
    (hf : SSet.PreservesSmallColimits.{w} (fibreMap f hF.1 (NFin.pt 1))) :
    IsPresentableCommutativeModule.{w} qW (functorModule.toBase C.proj f)
      (functorModule.toAlgebra C.proj f) :=
  isPresentableCommutativeModule_restrictAlong
    ((isPresentableCommutativeModule_selfModule_iff C).2 hC) hW hF hf

end FurtherNotions
