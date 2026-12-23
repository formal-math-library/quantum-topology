import Canon.Lemmas.FurtherTheory.FunctorBar.Levels
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.Objects
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.BarCompletion
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.BarSmall
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.ExteriorProducts
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.ModuleMaps
import Canon.Lemmas.FurtherTheorems.SmallTensor.Proofs.Universal

/-!
# Small tensor products of exterior products

Given a square of monoidal functors, the exterior product exhibits its corner as a relative tensor
product of small stable infinity-categories, if it does so for the Ind-completions and the exterior
products detect invertible edges of the Ind-completion.

## Main results

* `FurtherTheorems.SmallTensor.fibreMap_comp_barEnds`: the ends of a map of bar constructions.
* `FurtherTheorems.SmallTensor.isSmallStableTensor_exteriorProduct`: the statement.
-/

universe w

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat Opposite
open FurtherTheorems.PerfectStacks

namespace FurtherTheorems.SmallTensor

variable {A A' B B' C C' E E' : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1}
  {p' : A' ⟶ NDelta.{w + 1} 1} {qB : B ⟶ NDelta.{w + 1} 1} {qB' : B' ⟶ NDelta.{w + 1} 1}
  {qC : C ⟶ NDelta.{w + 1} 1} {qC' : C' ⟶ NDelta.{w + 1} 1} {qE : E ⟶ NDelta.{w + 1} 1}
  {qE' : E' ⟶ NDelta.{w + 1} 1} {f : A ⟶ B} {g : A ⟶ C} {f' : A' ⟶ B'} {g' : A' ⟶ C'} {hB : B ⟶ E}
  {hC : C ⟶ E} {hB' : B' ⟶ E'} {hC' : C' ⟶ E'} {φ : A' ⟶ A} {β : B' ⟶ B} {γ : C' ⟶ C} {ε : E' ⟶ E}

section

variable {M M' N N' : SSet.{w + 1}} {r : M ⟶ A} {l : N ⟶ A} {r' : M' ⟶ A'} {l' : N' ⟶ A'}

/-- A map of bar constructions is, at the ends, the product of its two parts. -/
theorem fibreMap_comp_barEnds {b : pullback r' l' ⟶ pullback r l}
    (h : b ≫ barToBase p r l = barToBase p' r' l') {m : M' ⟶ M} {n : N' ⟶ N}
    (hm : m ≫ r ≫ p = r' ≫ p') (hn : n ≫ l ≫ p = l' ≫ p')
    (h₁ : b ≫ pullback.fst _ _ = pullback.fst _ _ ≫ m)
    (h₂ : b ≫ pullback.snd _ _ = pullback.snd _ _ ≫ n) :
    InfinityCat.fibreMap b h (NDelta.pt fun _ => ⦋0⦌) ≫ barEnds p r l =
      barEnds p' r' l' ≫ (InfinityCat.fibreMap m hm _ ⊗ₘ InfinityCat.fibreMap n hn _) := by
  have e₁ := fibreMap_comp_eq h rfl rfl hm h₁ (NDelta.pt fun _ => ⦋0⦌)
  have e₂ := fibreMap_comp_eq h (FurtherTheory.StableRelativeTensor.snd_comp_eq_barToBase p _ _)
    (FurtherTheory.StableRelativeTensor.snd_comp_eq_barToBase p' _ _) hn h₂
    (NDelta.pt fun _ => ⦋0⦌)
  exact (CartesianMonoidalCategory.comp_lift _ _ _).trans
    ((congrArg₂ CartesianMonoidalCategory.lift e₁ e₂).trans
      (CartesianMonoidalCategory.lift_map _ _ _ _).symm)

end

/-- **Exterior products of small stable infinity-categories**: if on Ind-completions the exterior
product is a relative tensor product, among presentable stable infinity-categories, so it is on the
small ones, provided that its values detect invertible edges. -/
theorem isSmallStableTensor_exteriorProduct
    (hp : IsDeltaMonoidal 1 p) (hp' : IsDeltaMonoidal 1 p') (hqB : IsDeltaMonoidal 1 qB)
    (hqB' : IsDeltaMonoidal 1 qB') (hqC : IsDeltaMonoidal 1 qC) (hqC' : IsDeltaMonoidal 1 qC')
    (hqE : IsDeltaMonoidal 1 qE) (hqE' : IsDeltaMonoidal 1 qE')
    (hφ : IsMonoidalFunctor p' p φ) (hβ : IsMonoidalFunctor qB' qB β)
    (hγ : IsMonoidalFunctor qC' qC γ) (hε : IsMonoidalFunctor qE' qE ε)
    (hφi : IsIndCompletion.{w} (InfinityCat.fibreMap φ hφ.1 (NDelta.corolla 1)))
    (hβi : IsIndCompletion.{w} (InfinityCat.fibreMap β hβ.1 (NDelta.corolla 1)))
    (hγi : IsIndCompletion.{w} (InfinityCat.fibreMap γ hγ.1 (NDelta.corolla 1)))
    (hεi : IsIndCompletion.{w} (InfinityCat.fibreMap ε hε.1 (NDelta.corolla 1)))
    (hfβ : f' ≫ β = φ ≫ f) (hgγ : g' ≫ γ = φ ≫ g) (hBε : hB' ≫ ε = β ≫ hB)
    (hCε : hC' ≫ ε = γ ≫ hC)
    (hr : FurtherTheory.IsCocontinuouslyTensored.{w} (reversedMonoidal p)
      (rightModuleOfFunctor.toAlgebra qB f))
    (hl : FurtherTheory.IsCocontinuouslyTensored.{w} p (leftModuleOfFunctor.toAlgebra qC g))
    (hA : IsSmallStable.{w} (deltaUnderlying 1 p' : SSet.{w + 1}))
    (hB₀ : IsSmallStable.{w} (deltaUnderlying 1 qB' : SSet.{w + 1}))
    (hC₀ : IsSmallStable.{w} (deltaUnderlying 1 qC' : SSet.{w + 1}))
    (hE₀ : IsSmallStable.{w} (deltaUnderlying 1 qE' : SSet.{w + 1}))
    {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{w + 1})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P)
    (hPs : IsStableRelativeTensor.{w} p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g) P)
    {P' : functorBar qB' qC' f' g' ⟶ (deltaUnderlying 1 qE' : SSet.{w + 1})}
    (hP' : IsExteriorProduct qB' qC' qE' f' g' hB' hC' p' P')
    (hS : DetectsInvertible (Set.range
      ((P' ≫ InfinityCat.fibreMap ε hε.1 (NDelta.corolla 1)).app (op ⦋0⦌)))) :
    IsSmallStableTensor.{w} p' (rightModuleOfFunctor.toAlgebra qB' f')
      (leftModuleOfFunctor.toAlgebra qC' g') P' := by
  have hr' : IsLeftTensored (reversedMonoidal p') (rightModuleOfFunctor.toAlgebra qB' f') :=
    FurtherTheory.FunctorBar.isLeftTensored_of_eq
      (FurtherTheory.ModuleReversal.rightSelfTensored_eq_selfTensored _) hp'.reversedMonoidal
      hqB'.reversedMonoidal (FurtherTheory.ModuleReversal.isMonoidalFunctor_reversed hP'.1)
  have hl' : IsLeftTensored p' (leftModuleOfFunctor.toAlgebra qC' g') :=
    FurtherTheory.FunctorBar.isLeftTensored_of_eq rfl hp' hqC' hP'.2.1
  obtain ⟨m, hm, hma, hmc, hmi⟩ := exists_rightModuleMap hp hp' hqB hqB' hP.1 hP'.1 hφ hβ hβi hfβ
  obtain ⟨n, hn, hna, hnc, hni⟩ :=
    exists_leftModuleMap hp hp' hqC hqC' hP.2.1 hP'.2.1 hφ hγ hγi hgγ
  have hb := isFibrewiseIndCompletion_bar hr hl hr' hl' hφ hm hn hmc hnc hφi hmi hni
  obtain ⟨e, he⟩ := exists_isEquivalence_inverse
    (rightModuleOfFunctor.isEquivalence_fibreSource hp' hqB' hP'.1)
  obtain ⟨e', he'⟩ := exists_isEquivalence_inverse
    (leftModuleOfFunctor.isEquivalence_fibreSource hp' hqC' hP'.2.1)
  have hM := hB₀.of_isEquivalence he
  have hN := hC₀.of_isEquivalence he'
  have small : ∀ {S : SSet.{w + 1}}, IsSmallStable.{w} S → ∃ (S₀ : SSet.{w + 1}) (e : S₀ ⟶ S),
      (∀ n, Small.{w} (S₀.obj n)) ∧ InfinityCat.IsEquivalence e :=
    fun ⟨_, _, S₀, hS₀, e, he⟩ => ⟨S₀, e, hS₀, he⟩
  refine isSmallStableTensor_of_isStableRelativeTensor hPs hb
    (exists_small_fibre_bar hr' hl' (small hA) (small hM) (small hN)) hmi hni hεi hM hN hE₀
    (FurtherTheory.isEquivalence_barEnds_of_isLeftTensored
      (FurtherTheory.RightTensored.isCoCartesianFibration hr.tensored) hl.tensored)
    (FurtherTheory.isEquivalence_barEnds_of_isLeftTensored
      (FurtherTheory.RightTensored.isCoCartesianFibration hr') hl') (fun h => ?_) ?_ hS
  · exact (fibreMap_comp_barEnds h _ _ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)) ▸
      areNaturallyEquivalent_refl _
  · exact areNaturallyEquivalent_exteriorProduct hqE hqE' hε hBε hCε hP' hP
      (by rw [pullback.lift_fst_assoc, Category.assoc, hma])
      (by rw [pullback.lift_snd_assoc, Category.assoc, hna])

end FurtherTheorems.SmallTensor
