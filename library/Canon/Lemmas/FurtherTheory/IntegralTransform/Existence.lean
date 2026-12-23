import Canon.Lemmas.FurtherTheory.IntegralTransform.LinearAdjoint
import Canon.Lemmas.FurtherTheory.IntegralTransform.Unique

/-!
# Existence of integral transforms

Let the functor that `hC : C ⟶ E` induces on infinity-categories tensored over `A` have a right
adjoint `R` among linear functors.  Then the tensor products `hB b ⊗ K`, followed by `R`, are an
integral transform.

## Main results

* `exists_isIntegralTransform`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat leftModuleOfFunctor
open MonoidalClosed (uncurry)

namespace FurtherTheory.IntegralTransform

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E}
  {hC : C ⟶ E}

/-- **Existence.**  If the functor that `hC` induces on infinity-categories tensored over `A` has a
right adjoint among linear functors, the integral transform exists, provided that the functors
preserve small colimits. -/
theorem exists_isIntegralTransform (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f)
    (hg : IsMonoidalFunctor p qC g) (hhB : IsMonoidalFunctor qB qE hB)
    (hhC : IsMonoidalFunctor qC qE hC) (hfg : f ≫ hB = g ≫ hC)
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {hM : Quasicategory (leftModuleOfFunctor qC g)}
    {hN : Quasicategory (leftModuleOfFunctor qE (g ≫ hC))}
    {R : leftModuleOfFunctor qE (g ≫ hC) ⟶ leftModuleOfFunctor qC g}
    {adj : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (hadj : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra qC g)
      (toAlgebra qE (g ≫ hC)) adj)
    (hR : SSet.PreservesSmallColimits.{w} hadj.2.1.underlying)
    (hcolim : ∀ P, IsMonoidalProduct qE P → ∀ K, SSet.PreservesSmallColimits.{w}
      (fibreMap hB hhB.1 (NDelta.corolla 1) ≫ lift (𝟙 _) (SSet.const K) ≫ P)) :
    ∃ Φ, IsIntegralTransform.{w} p qB f g hB hC hhC.1 Φ := by
  have key := exists_tensorFamily hp hqB hqE hf hhB
  rw [hfg] at key
  obtain ⟨T, η, hT, hTK, η₀, η₁, hη, hηi, hu⟩ := key
  have hgE := isMonoidalFunctor_comp hg hhC
  obtain ⟨P, hP⟩ := hqE.exists_isMonoidalProduct
  have hpc := hp.isCoCartesianFibration
  have := quasicategory_nDelta_one.{u}
  have := hqE.isCoCartesianFibration.1
  have := hqC.isCoCartesianFibration.1
  have := (hgE.isCoCartesianFibration_module hpc hqE.isCoCartesianFibration).1
  have : Quasicategory (tensoredUnderlying p (toAlgebra qE (g ≫ hC)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have e := ModuleAlong.isEquivalence_fibreSource_zero hp hqB hf.1
  have := e.1
  have := e.2.1
  have hRl : IsLinearFunctor p (toAlgebra qE (g ≫ hC)) (toAlgebra qC g) R := hadj.2.1
  have hκ : adj.counit ≫ toAlgebra qE (g ≫ hC) = fst _ _ ≫ toAlgebra qE (g ≫ hC) := hadj.2.2.2.1
  obtain ⟨Φ, hΦ⟩ := exists_hom_linearFunctorsOn (p := p) (r := toAlgebra qB f)
    (s := toAlgebra qC g)
    (P := fun F => ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) F,
      SSet.PreservesSmallColimits.{w} h.underlying)
    (T ≫ R) (by rw [Category.assoc, hRl.1, hT]) fun K => by
      rw [← Category.assoc]
      refine ⟨(hTK K).comp hRl, (hTK K).comp hRl, ?_⟩
      rw [IsLinearFunctor.underlying_comp (hTK K) hRl]
      have h₁ := FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent.{w}
          (hu K (hTK K) hgE.1 P hP)
      have h₂ := PresentableObj.preservesSmallColimits_comp e.preservesSmallColimits (hcolim P hP K)
      have h₃ := ModuleAlong.preservesSmallColimits_of_comp
        (ModuleAlong.isEquivalence_fibreSource_zero hp hqE hgE.1) (h₁.2 h₂)
      exact PresentableObj.preservesSmallColimits_comp h₃ hR
  have hΦ' : uncurry (Φ ≫ (cocontinuousLinearFunctors.{w} p (toAlgebra qB f)
      (toAlgebra qC g)).ι) = T ≫ R := hΦ
  refine ⟨Φ, hf, hg, hhB, hhC, hfg, ?_⟩
  -- the diagonal of the square of the two transformations
  let ε : transformData qB f hB qE ⊗ Δ[1] ⟶ leftModuleOfFunctor qE (g ≫ hC) :=
    lift η (snd _ _) ≫ adj.counit
  have hε₀ : ι₀ ≫ ε = pullback.fst _ _ ≫ T ≫ R ≫ φ := by
    have h : ι₀ ≫ lift η (snd _ _) = (ι₀ ≫ η) ≫ ι₀ := by
      ext d x <;> rfl
    rw [reassoc_of% h, adj.ι₀_counit]
    exact (reassoc_of% η₀) _
  have hε₁ : ι₁ ≫ ε = ι₁ ≫ η := by
    have h : ι₁ ≫ lift η (snd _ _) = (ι₁ ≫ η) ≫ ι₁ := by
      ext d x <;> rfl
    rw [reassoc_of% h, adj.ι₁_counit, Category.comp_id]
  have hεA : ε ≫ toAlgebra qE (g ≫ hC) =
      fst _ _ ≫ pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra qB f := by
    rw [Category.assoc, hκ, lift_fst_assoc, hη]
  have hs : pullback.snd _ _ ≫ selfTensored.toOperad qE = toAlgebra qE (g ≫ hC) ≫ g ≫ hC :=
    pullback.condition.symm
  refine ⟨ε ≫ pullback.snd _ _, ?_, ?_, ?_, fun z hz => ?_⟩
  · rw [Category.assoc, reassoc_of% hε₀]
    refine Eq.trans (congrArg (pullback.fst _ _ ≫ T ≫ R ≫ ·) hφa) ?_
    apply congrArg (pullback.fst _ _ ≫ · ≫ arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC) hΦ'.symm
  · rw [← Category.assoc, hε₁, Category.assoc, η₁]
  · rw [Category.assoc, hs, reassoc_of% hεA, output_toOperad hfg]
  · let a : transformData qB f hB qE ⟶ A := pullback.fst _ _ ≫ fst _ _ ≫ toAlgebra qB f
    have hb : pullback.snd _ _ ≫ transformSquares.output qE ≫ selfTensored.toBase qE = a ≫ p := by
      rw [output_toBase hf.1 hhB.1]
      simp only [a, Category.assoc]
    have hv := isRightAdjointValue_counit_of_isInvertibleEdge hp hqC hqE hg hhC hφa hadj
      (lift (SSet.const z) (𝟙 Δ[1]) ≫ η) (a := a.app _ z)
      (by rw [Category.assoc, hη, lift_fst_assoc, const_comp])
      ((congrArg (fun F => F.app (op ⦋0⦌) z) hb).symm.trans hz) (hηi z)
    have h₀ : (lift (SSet.const z) (𝟙 Δ[1]) ≫ η).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        T.app (op ⦋0⦌) ((pullback.fst _ _ : transformData qB f hB qE ⟶ _).app (op ⦋0⦌) z) := by
      have h : SSet.const (X := Δ[0]) z ≫ ι₀ =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ lift (SSet.const z) (𝟙 Δ[1]) := by
        rw [ι₀, comp_lift, comp_lift, Category.comp_id, Category.comp_id, comp_const, comp_const]
      have h' := congrArg (fun F => F.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (h =≫ η)
      rw [Category.assoc, Category.assoc, η₀] at h'
      simp only [NatTrans.comp_app_apply, InfinityCat.const_app_vertex] at h' ⊢
      exact h'.symm
    have h₁ : lift (lift (SSet.const z) (𝟙 Δ[1]) ≫ η) (𝟙 Δ[1]) ≫ adj.counit ≫
        source qE (g ≫ hC) = lift (SSet.const z) (𝟙 Δ[1]) ≫ (ε ≫ pullback.snd _ _) ≫
          selfTensored.source qE := by
      have h : lift (SSet.const z) (𝟙 Δ[1]) ≫ lift η (snd _ _) =
          lift (lift (SSet.const z) (𝟙 Δ[1]) ≫ η) (𝟙 Δ[1]) := by rw [comp_lift, lift_snd]
      simp only [ε, Category.assoc]
      rw [reassoc_of% h, source]
    rw [h₀, h₁] at hv
    exact (congrArg (fun F : leftModuleOfFunctor qB f ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      leftModuleOfFunctor qC g => IsRightAdjointValue hC hhC.1
        ((source qC g).app _ (F.app _ ((pullback.fst _ _ :
          transformData qB f hB qE ⟶ _).app _ z))) (SSet.yonedaEquiv (lift (SSet.const z)
            (𝟙 Δ[1]) ≫ (ε ≫ pullback.snd _ _) ≫ selfTensored.source qE))) hΦ').mpr hv

end FurtherTheory.IntegralTransform
