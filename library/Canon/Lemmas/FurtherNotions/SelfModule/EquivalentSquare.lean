import Canon.Lemmas.InfinityCat.CommutativeModuleEquivalence
import Canon.Lemmas.InfinityCat.FunctorModule.ColimitMap
import Canon.Lemmas.InfinityCat.IsofibrationEquivalence
import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra
import Canon.Lemmas.FurtherNotions.SelfModule.EquivalentFunctors

/-!
# Modules of equivalent symmetric monoidal functors between equivalent categories

A symmetric monoidal functor makes its target a module over its source.  If two such functors agree
after symmetric monoidal equivalences of their sources and of their targets, the modules are
equivalent, over the finite sets with a marked point and over the algebra that acts.

See more: Lurie, *Higher algebra*, Section 4.5.1.

## Main results

* `FurtherNotions.isEquivalenceOver_lift`: equivalences of modules.
* `FurtherNotions.isEquivalence_functorModule_map`: equivalences of the targets.
* `FurtherNotions.exists_isEquivalenceOver_of_square`: equivalences of sources and targets.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V W M N : SSet.{u}} {q : V ⟶ NFin.{u}} {qW : W ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}
  {r : M ⟶ V} {s' : N ⟶ NMarked.{u} Unit} {r' : N ⟶ V}

/-- An equivalence of modules over the algebra and the marked sets is one over the two. -/
theorem isEquivalenceOver_lift (h : IsCommutativeModule q s r) (h' : IsCommutativeModule q s' r')
    {F : M ⟶ N} (hF : IsEquivalence F) (hs : F ≫ s' = s) (hr : F ≫ r' = r) :
    IsEquivalenceOver (lift s r) (lift s' r') F := by
  let b : (pullback q NMarked.collapse : SSet.{u}) ⟶ NMarked.{u} Unit ⊗ V :=
    lift (pullback.snd _ _) (pullback.fst _ _)
  have hb : pullback.lift r s h.comp_eq ≫ b = lift s r := by
    rw [comp_lift, pullback.lift_snd, pullback.lift_fst]
  have hb' : pullback.lift r' s' h'.comp_eq ≫ b = lift s' r' := by
    rw [comp_lift, pullback.lift_snd, pullback.lift_fst]
  have h₁ := h.innerFibration_lift
  have h₂ := h'.innerFibration_lift
  rw [← hb] at h₁ ⊢
  rw [← hb'] at h₂ ⊢
  refine (hF.isEquivalenceOver_of_isIsofibration h.isIsofibration h'.isIsofibration ?_).comp_base
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hr]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hs]

variable {B T : SSet.{u}} {qB : B ⟶ NFin.{u}} {qT : T ⟶ NFin.{u}} {fB : V ⟶ B} {fT : V ⟶ T}
  {h : B ⟶ T} {g : V ⟶ W} {F : W ⟶ T}

/-- A symmetric monoidal equivalence is an equivalence of modules. -/
theorem isEquivalence_functorModule_map (hV : IsSymmetricMonoidal q) (hB : IsSymmetricMonoidal qB)
    (hT : IsSymmetricMonoidal qT) (hfB : IsSymMonFunctor q qB fB) (hfT : IsSymMonFunctor q qT fT)
    (hh : IsSymMonFunctor qB qT h) (e : fB ≫ h = fT)
    (h₁ : IsEquivalence (fibreMap h hh.1 (NFin.pt 1))) :
    IsEquivalence (functorModule.map hh e) := by
  refine (isCommutativeModule_functorModule hV hB hfB).isEquivalence_of_underlying
    (isCommutativeModule_functorModule hV hT hfT) (functorModule.map_toAlgebra hh e)
    (functorModule.map_toBase hh e)
    (fun x hx => functorModule.isCoCartesianEdge_map hh e hV hB hT hfB hfT hx) ?_
  exact .of_comp_right (isEquivalence_functorModuleFamily_zero hV hT hfT)
    (functorModule.fibreMap_map_family hh e 0 ▸
      (isEquivalence_functorModuleFamily_zero hV hB hfB).comp h₁)

/-- Symmetric monoidal functors `fB : V ⟶ B` and `F : W ⟶ T` that are equivalent, through
symmetric monoidal equivalences of `V` with `W` and of `B` with `T`, give equivalent modules. -/
theorem exists_isEquivalenceOver_of_square (hV : IsSymmetricMonoidal q)
    (hW : IsSymmetricMonoidal qW) (hB : IsSymmetricMonoidal qB) (hT : IsSymmetricMonoidal qT)
    (hfB : IsSymMonFunctor q qB fB) (hF : IsSymMonFunctor qW qT F) (hh : IsSymMonFunctor qB qT h)
    (hhr : (MorphismProperty.monomorphisms SSet.{u}).rlp h) (hg : IsSymMonFunctor q qW g)
    (hgr : (MorphismProperty.monomorphisms SSet.{u}).rlp g)
    (e : AreNaturallyEquivalent (fB ≫ h) (g ≫ F)) :
    ∃ G, IsEquivalenceOver (lift (functorModule.toBase qB fB) (functorModule.toAlgebra qB fB ≫ g))
      (lift (functorModule.toBase qT F) (functorModule.toAlgebra qT F)) G := by
  have comp {A B C : SSet.{u}} {a : A ⟶ NFin.{u}} {b : B ⟶ NFin.{u}} {c : C ⟶ NFin.{u}} {f : A ⟶ B}
      {f' : B ⟶ C} (h : IsSymMonFunctor a b f) (h' : IsSymMonFunctor b c f') :
      IsSymMonFunctor a c (f ≫ f') :=
    ⟨by rw [Category.assoc, h'.1, h.1], fun x hx => h'.2 _ (h.2 _ hx)⟩
  have := hT.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (fibre qT (NFin.pt 1) : SSet.{u}) := quasicategory_fibre _ _
  have ha := isEquivalence_functorModule_map hV hB hT hfB (comp hfB hh) hh rfl
    (isEquivalence_of_rlp (rlp_fibreMap hhr hh.1 (NFin.pt 1)))
  obtain ⟨b, hb⟩ := exists_isEquivalenceOver_functorModule hV hT (comp hfB hh) (comp hg hF) e
  let c : functorModule qT (g ≫ F) ⟶ functorModule qT F :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g)
      (pullback.condition.trans (Category.assoc _ _ _).symm)
  have hc₁ : c ≫ pullback.fst _ _ = pullback.fst _ _ := pullback.lift_fst _ _ _
  have hc₂ : c ≫ pullback.snd _ _ = pullback.snd _ _ ≫ g := pullback.lift_snd _ _ _
  have hN := isCommutativeModule_functorModule hW hT hF
  have : Quasicategory (functorModule qT F) := hN.isIsofibration.1
  have := (isCommutativeModule_functorModule hV hT (comp hfB hh)).isIsofibration.1
  have := (isCommutativeModule_functorModule hV hT (comp hg hF)).isIsofibration.1
  have hc : IsEquivalence c := isEquivalence_of_rlp (MorphismProperty.of_isPullback
    (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) (IsPullback.of_right (by
      rw [hc₁]
      exact IsPullback.of_hasPullback (selfModule.toAlgebra qT) (g ≫ F)) hc₂
        (IsPullback.of_hasPullback _ F)).flip hgr)
  have hb₁ := congrArg (· ≫ fst _ _) hb.1
  have hb₂ := congrArg (· ≫ snd _ _) hb.1
  simp only [Category.assoc, lift_fst, lift_snd] at hb₁ hb₂
  refine ⟨functorModule.map hh rfl ≫ b ≫ c, isEquivalenceOver_lift (isCommutativeModule_comp
    (isCommutativeModule_functorModule hV hB hfB) hW hg hgr) hN
      (ha.comp (hb.isEquivalence.comp hc)) ?_ ?_⟩
  · have : c ≫ functorModule.toBase qT F = functorModule.toBase qT (g ≫ F) := by
      rw [functorModule.toBase, reassoc_of% hc₁, functorModule.toBase]
    rw [Category.assoc, Category.assoc, this, hb₁, functorModule.map_toBase]
  · have : c ≫ functorModule.toAlgebra qT F = functorModule.toAlgebra qT (g ≫ F) ≫ g := hc₂
    rw [Category.assoc, Category.assoc, this, reassoc_of% hb₂, functorModule.map_toAlgebra_assoc]

end FurtherNotions
