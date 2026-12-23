import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction
import Canon.Lemmas.FurtherTheory.RelativeTensor.RightSegal
import Canon.Lemmas.FurtherTheory.StableRelativeTensor.LevelColimits
import Canon.Lemmas.InfinityCat.CoCartesianTransfer
import Canon.Lemmas.LanglandsTheory.RankOne.LeftTensored

/-!
# CoCartesian edges of the bar construction

Let `A` act on `B` from the right and on `C` from the left, through monoidal functors.  An edge of
the bar construction of `B` and `C` over `A` is coCartesian over `N(Δᵒᵖ)` if and only if its three
components are: those in `A`, in `B` and in `C`.

## Main results

* `FurtherTheory.isCoCartesianEdge_bar_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A B C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {F : A ⟶ B} {G : A ⟶ C}

/-- The coCartesian edges of `B`, as tensored over `A` from the right. -/
theorem isCoCartesianEdge_right_iff (hp : IsDeltaMonoidal 1 p) (hB : IsDeltaMonoidal 1 qB)
    (hF : IsMonoidalFunctor p qB F) (e : (leftModuleOfFunctor (reversedMonoidal qB) F) _⦋1⦌) :
    IsCoCartesianEdge (leftModuleOfFunctor.toAlgebra (reversedMonoidal qB) F ≫ p) e ↔
      IsCoCartesianEdge p ((leftModuleOfFunctor.toAlgebra (reversedMonoidal qB) F).app _ e) ∧
        IsCoCartesianEdge qB ((leftModuleOfFunctor.source (reversedMonoidal qB) F).app _ e) := by
  have h := (ModuleReversal.isMonoidalFunctor_reversed hF).isCoCartesianEdge_module_iff
    hp.reversedMonoidal.isCoCartesianFibration hB.reversedMonoidal.isCoCartesianFibration e
  rw [ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff,
    ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff] at h
  rw [← h, ← ModuleReversal.isCoCartesianEdge_reversedMonoidal_iff]
  exact iff_of_eq (congrArg (IsCoCartesianEdge · e) (Category.assoc _ _ _))

/-- The bar construction is a coCartesian fibration over `N(Δᵒᵖ)`. -/
theorem isCoCartesianFibration_bar (hp : IsDeltaMonoidal 1 p) (hB : IsDeltaMonoidal 1 qB)
    (hC : IsDeltaMonoidal 1 qC) (hF : IsMonoidalFunctor p qB F) (hG : IsMonoidalFunctor p qC G) :
    IsCoCartesianFibration (barToBase p (leftModuleOfFunctor.toAlgebra (reversedMonoidal qB) F)
      (leftModuleOfFunctor.toAlgebra qC G)) :=
  have hr := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp.reversedMonoidal
    hB.reversedMonoidal (ModuleReversal.isMonoidalFunctor_reversed hF)
  have hl := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hC hG
  (StableRelativeTensor.isCoCartesianFibration_and_components hp.isCoCartesianFibration
    (RightTensored.isCoCartesianFibration hr) hl.isCoCartesianFibration
    (RightTensored.isCoCartesianEdge_map hr) hl.isCoCartesianEdge_map hl.isIsofibration).1

/-- **The coCartesian edges of the bar construction** are those with coCartesian components. -/
theorem isCoCartesianEdge_bar_iff (hp : IsDeltaMonoidal 1 p) (hB : IsDeltaMonoidal 1 qB)
    (hC : IsDeltaMonoidal 1 qC) (hF : IsMonoidalFunctor p qB F) (hG : IsMonoidalFunctor p qC G)
    (e : (pullback (leftModuleOfFunctor.toAlgebra (reversedMonoidal qB) F)
      (leftModuleOfFunctor.toAlgebra qC G)) _⦋1⦌) :
    IsCoCartesianEdge (barToBase p _ _) e ↔
      IsCoCartesianEdge p ((pullback.fst _ _ ≫
        leftModuleOfFunctor.toAlgebra (reversedMonoidal qB) F).app _ e) ∧
      IsCoCartesianEdge qB ((pullback.fst _ _ ≫
        leftModuleOfFunctor.source (reversedMonoidal qB) F).app _ e) ∧
      IsCoCartesianEdge qC ((pullback.snd _ _ ≫ leftModuleOfFunctor.source qC G).app _ e) := by
  have hr := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp.reversedMonoidal
    hB.reversedMonoidal (ModuleReversal.isMonoidalFunctor_reversed hF)
  have hl := LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hC hG
  have hc := (StableRelativeTensor.isCoCartesianFibration_and_components hp.isCoCartesianFibration
    (RightTensored.isCoCartesianFibration hr) hl.isCoCartesianFibration
    (RightTensored.isCoCartesianEdge_map hr) hl.isCoCartesianEdge_map hl.isIsofibration).2 e
  have h₁ := isCoCartesianEdge_right_iff hp hB hF ((pullback.fst
    (leftModuleOfFunctor.toAlgebra (reversedMonoidal qB) F)
    (leftModuleOfFunctor.toAlgebra qC G)).app _ e)
  have h₂ := hG.isCoCartesianEdge_module_iff hp.isCoCartesianFibration hC.isCoCartesianFibration
    ((pullback.snd (leftModuleOfFunctor.toAlgebra (reversedMonoidal qB) F)
      (leftModuleOfFunctor.toAlgebra qC G)).app _ e)
  simp only [NatTrans.comp_app_apply]
  refine ⟨fun he => ⟨(h₁.1 (hc he).1).1, (h₁.1 (hc he).1).2, (h₂.1 (hc he).2).2⟩,
    fun ⟨hA, hB', hC'⟩ => ?_⟩
  have := hl.isIsofibration.2.2.1
  refine isCoCartesianEdge_fibreProduct (IsPullback.of_hasPullback _ _).flip rfl
    hp.isCoCartesianFibration.1 hl.isCoCartesianEdge_map (h₂.2 ⟨?_, hC'⟩) (h₁.2 ⟨hA, hB'⟩)
  rwa [← NatTrans.comp_app_apply, ← pullback.condition, NatTrans.comp_app_apply]

/-- An equivalence over `N(Δᵒᵖ)` preserves coCartesian edges. -/
theorem isCoCartesianEdge_app_of_isEquivalence {M N : SSet.{u}} {K : M ⟶ N} {r : M ⟶ NDelta.{u} 1}
    {s : N ⟶ NDelta.{u} 1} (hK : InfinityCat.IsEquivalence K) (h : K ≫ s = r) {e : M _⦋1⦌}
    (he : IsCoCartesianEdge r e) : IsCoCartesianEdge s (K.app _ e) := by
  subst h
  exact hK.isCoCartesianEdge_app (fun _ => Iso.refl _)
    (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) he

end FurtherTheory
