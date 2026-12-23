import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Cocontinuous
import Canon.Lemmas.FurtherTheory.ModuleAlong.ModuleMap
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction
import Canon.Lemmas.FurtherTheory.ProductTensor.ProductAlgebraModule
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.FilteredColimits

/-!
# Maps of the modules of monoidal functors

A square of monoidal functors `f' ≫ β = φ ≫ f` gives a map from the module of `f'` to that of `f`.
It preserves coCartesian edges, and it is an Ind-completion of underlying infinity-categories if `β`
is one.

## Main results

* `FurtherTheorems.SmallTensor.exists_leftModuleMap`, `FurtherTheorems.SmallTensor.exists_rightModuleMap`:
  the maps of left and of right modules.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat

namespace FurtherTheorems.SmallTensor

variable {A A' B B' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {p' : A' ⟶ NDelta.{u} 1}
  {q : B ⟶ NDelta.{u} 1} {q' : B' ⟶ NDelta.{u} 1} {f : A ⟶ B} {f' : A' ⟶ B'} {φ : A' ⟶ A}
  {β : B' ⟶ B} (hp : IsDeltaMonoidal 1 p) (hp' : IsDeltaMonoidal 1 p') (hq : IsDeltaMonoidal 1 q)
  (hq' : IsDeltaMonoidal 1 q') (hf : IsMonoidalFunctor p q f) (hf' : IsMonoidalFunctor p' q' f')
  (hφ : IsMonoidalFunctor p' p φ) (hβ : IsMonoidalFunctor q' q β)
  (hβi : IsIndCompletion.{w} (InfinityCat.fibreMap β hβ.1 (NDelta.corolla 1))) (h : f' ≫ β = φ ≫ f)

include hp hp' hq hq' hf hf' hφ hβi h

/-- **The map of left modules** of a square of monoidal functors. -/
theorem exists_leftModuleMap :
    ∃ (S : leftModuleOfFunctor q' f' ⟶ leftModuleOfFunctor q f)
      (hS : S ≫ leftModuleOfFunctor.toAlgebra q f = leftModuleOfFunctor.toAlgebra q' f' ≫ φ),
      S ≫ leftModuleOfFunctor.arrow q f =
        leftModuleOfFunctor.arrow q' f' ≫ (ihom (Δ[1] : SSet.{u})).map β ∧
      (∀ e, IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra q' f' ≫ p') e →
        IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra q f ≫ p) (S.app _ e)) ∧
      IsIndCompletion.{w} (InfinityCat.fibreMap (p := leftModuleOfFunctor.toAlgebra q' f' ≫ p')
        (q := leftModuleOfFunctor.toAlgebra q f ≫ p) S
        (by rw [← Category.assoc, hS, Category.assoc, hφ.1]) (NDelta.pt fun _ => ⦋0⦌)) := by
  obtain ⟨S, hS, hS'⟩ := FurtherTheory.exists_moduleMap hβ h
  have hs : S ≫ leftModuleOfFunctor.source q f = leftModuleOfFunctor.source q' f' ≫ β := by
    have := congrArg (· ≫ arrowEnd _ 0) hS'
    simp only [Category.assoc, map_arrowEnd] at this
    exact this
  refine ⟨S, hS, hS', fun e he => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := (hf'.isCoCartesianEdge_module_iff hp'.isCoCartesianFibration
      hq'.isCoCartesianFibration e).1 he
    refine (hf.isCoCartesianEdge_module_iff hp.isCoCartesianFibration
      hq.isCoCartesianFibration _).2 ⟨?_, ?_⟩
    · rw [← NatTrans.comp_app_apply, hS, NatTrans.comp_app_apply]
      exact hφ.2 _ h₁
    · rw [← NatTrans.comp_app_apply, hs, NatTrans.comp_app_apply]
      exact hβ.2 _ h₂
  · refine isIndCompletion_of_square hβi
      (leftModuleOfFunctor.isEquivalence_fibreSource hp' hq' hf')
      (leftModuleOfFunctor.isEquivalence_fibreSource hp hq hf) ?_
    refine (congrArg (AreNaturallyEquivalent _)
      ((cancel_mono (fibre q (NDelta.corolla 1)).ι).1 ?_)).mp (areNaturallyEquivalent_refl _)
    exact congrArg ((fibre _ _).ι ≫ ·) hs

/-- **The map of right modules** of a square of monoidal functors. -/
theorem exists_rightModuleMap :
    ∃ (S : rightModuleOfFunctor q' f' ⟶ rightModuleOfFunctor q f)
      (hS : S ≫ rightModuleOfFunctor.toAlgebra q f = rightModuleOfFunctor.toAlgebra q' f' ≫ φ),
      S ≫ rightModuleOfFunctor.arrow q f =
        rightModuleOfFunctor.arrow q' f' ≫ (ihom (Δ[1] : SSet.{u})).map β ∧
      (∀ e, IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra q' f' ≫ p') e →
        IsCoCartesianEdge (rightModuleOfFunctor.toAlgebra q f ≫ p) (S.app _ e)) ∧
      IsIndCompletion.{w} (InfinityCat.fibreMap (p := rightModuleOfFunctor.toAlgebra q' f' ≫ p')
        (q := rightModuleOfFunctor.toAlgebra q f ≫ p) S
        (by rw [← Category.assoc, hS, Category.assoc, hφ.1]) (NDelta.pt fun _ => ⦋0⦌)) := by
  let S : rightModuleOfFunctor q' f' ⟶ rightModuleOfFunctor q f :=
    pullback.map _ _ _ _ φ (FurtherTheory.rightSelfTensoredMap hβ) β h
      (FurtherTheory.rightSelfTensoredMap_toOperad hβ).symm
  have hS : S ≫ rightModuleOfFunctor.toAlgebra q f = rightModuleOfFunctor.toAlgebra q' f' ≫ φ :=
    pullback.lift_fst _ _ _
  have hS' : S ≫ rightModuleOfFunctor.arrow q f =
      rightModuleOfFunctor.arrow q' f' ≫ (ihom (Δ[1] : SSet.{u})).map β := by
    have e : S ≫ pullback.snd _ _ = pullback.snd _ _ ≫ FurtherTheory.rightSelfTensoredMap hβ :=
      pullback.lift_snd _ _ _
    rw [rightModuleOfFunctor.arrow, rightModuleOfFunctor.arrow, reassoc_of% e, Category.assoc,
      FurtherTheory.rightSelfTensoredMap, Subcomplex.lift_ι]
  have hs : S ≫ rightModuleOfFunctor.source q f = rightModuleOfFunctor.source q' f' ≫ β := by
    have := congrArg (· ≫ arrowEnd _ 0) hS'
    simp only [Category.assoc, map_arrowEnd] at this
    exact this
  refine ⟨S, hS, hS', fun e he => ?_, ?_⟩
  · obtain ⟨h₁, h₂⟩ := (FurtherTheory.ModuleReversal.isCoCartesianEdge_module_iff hf'
      hp'.isCoCartesianFibration hq'.isCoCartesianFibration e).1 he
    refine (FurtherTheory.ModuleReversal.isCoCartesianEdge_module_iff hf hp.isCoCartesianFibration
      hq.isCoCartesianFibration _).2 ⟨?_, ?_⟩
    · rw [← NatTrans.comp_app_apply, hS, NatTrans.comp_app_apply]
      exact hφ.2 _ h₁
    · rw [← NatTrans.comp_app_apply, hs, NatTrans.comp_app_apply]
      exact hβ.2 _ h₂
  · refine isIndCompletion_of_square hβi
      (rightModuleOfFunctor.isEquivalence_fibreSource hp' hq' hf')
      (rightModuleOfFunctor.isEquivalence_fibreSource hp hq hf) ?_
    refine (congrArg (AreNaturallyEquivalent _)
      ((cancel_mono (fibre q (NDelta.corolla 1)).ι).1 ?_)).mp (areNaturallyEquivalent_refl _)
    exact congrArg ((fibre _ _).ι ≫ ·) hs

end FurtherTheorems.SmallTensor
