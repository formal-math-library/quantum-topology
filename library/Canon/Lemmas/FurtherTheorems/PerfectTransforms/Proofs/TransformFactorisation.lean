import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.PullbackTransform

/-!
# Integral transforms as restricted free functors

Let `f : A ⟶ B`, `hB : B ⟶ D` and `hC : C ⟶ D` be monoidal functors, the last one under `A` with a
linear right adjoint.  An object of `D` is the value at the unit of a functor from `B` to `D` linear
over `B`, unique up to equivalence.  The integral transform to functors from `B` to `C` linear over
`A` restricts the scalars of this functor to `A` and follows it by the right adjoint.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_transform_id`: functors out of the base.
* `FurtherTheorems.PerfectTransforms.exists_isEquivalence_comp`: the factorisation.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  fullSubcomplex
open InfinityCat InfinityCat.leftModuleOfFunctor IntegralKernel

namespace FurtherTheorems.PerfectTransforms

variable {A B C D : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qD : D ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ D}
  {hC : C ⟶ D} {gD : A ⟶ D}

/-- **Functors out of the base** that are linear over it are the transforms of unique kernels. -/
theorem exists_transform_id (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC)
    (hg : IsMonoidalFunctor p qC g)
    (hgc : SSet.PreservesSmallColimits.{w} (fibreMap g hg.1 (NDelta.corolla 1)))
    [hC₀ : Quasicategory (deltaUnderlying 1 qC : SSet.{u})]
    (hCK : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (deltaUnderlying 1 qC : SSet.{u}))
    {Q : (deltaUnderlying 1 qC : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶
      (deltaUnderlying 1 qC : SSet.{u})} (hQ : IsMonoidalProduct qC Q)
    (hQc : ∀ K, SSet.PreservesSmallColimits.{w} (lift (𝟙 _) (SSet.const K) ≫ Q)) :
    ∃ T : (deltaUnderlying 1 qC : SSet.{u}) ⟶
        cocontinuousLinearFunctors.{w} p (toAlgebra p (𝟙 A)) (toAlgebra qC g),
      IsIntegralTransform.{w} p p (𝟙 _) g g (𝟙 _) (Category.id_comp _) T ∧
        IsEquivalence T := by
  have := hp.isCoCartesianFibration.1
  have := (hg.isLeftTensored_module hp hqC).isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have hM : Quasicategory (leftModuleOfFunctor qC g) :=
    quasicategory_of_innerFibration (toAlgebra qC g ≫ p)
  have hid := IsMonoidalFunctor.id qC
  obtain ⟨φ, hφ, _, _, R, r, hr, hR⟩ :=
    exists_isLinearAdjunction_of_eq.{w} p (Category.comp_id g).symm hM
  obtain ⟨adj⟩ : Nonempty (InfinityCat.Adjunction
      (ObjectProperty.homMk (fibreMap (𝟙 _) hid.1 (NDelta.corolla 1)) :
        (⟨_, hC₀⟩ : QCat.{u}) ⟶ ⟨_, hC₀⟩) (𝟙 _)) := by
    have e : (ObjectProperty.homMk (fibreMap (𝟙 _) hid.1 (NDelta.corolla 1)) :
        (⟨_, hC₀⟩ : QCat.{u}) ⟶ ⟨_, hC₀⟩) = 𝟙 _ :=
      ObjectProperty.hom_ext _ (fibreMap_id (p := qC) (NDelta.corolla 1))
    rw [e]
    exact ⟨InfinityCat.Adjunction.ofIso _ _ (Category.id_comp _) (Category.id_comp _)⟩
  obtain ⟨-, T, -, hT, hTe, -⟩ := exists_transform_self hp hqC hqC hg hg hid
    ((Category.id_comp _).trans (Category.comp_id _).symm) hgc hgc hφ hr hR hCK hQ hQc hCK hQ hQc
    adj
  exact ⟨T, hT, hTe⟩

/-- **Integral transforms are restricted free functors**, followed by the linear right adjoint. -/
theorem exists_isEquivalence_comp (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hqC : IsDeltaMonoidal 1 qC) (hqD : IsDeltaMonoidal 1 qD) (hf : IsMonoidalFunctor p qB f)
    (hg : IsMonoidalFunctor p qC g) (hhB : IsMonoidalFunctor qB qD hB)
    (hhC : IsMonoidalFunctor qC qD hC) (hfg : f ≫ hB = g ≫ hC) (hgD : g ≫ hC = gD)
    (hBc : SSet.PreservesSmallColimits.{w} (fibreMap hB hhB.1 (NDelta.corolla 1)))
    [hC₀ : Quasicategory (deltaUnderlying 1 qC : SSet.{u})]
    [hD₀ : Quasicategory (deltaUnderlying 1 qD : SSet.{u})]
    -- the linear right adjoint of `hC` over `A`
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qD gD}
    (hφ : φ ≫ arrow qD gD = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {hM : Quasicategory (leftModuleOfFunctor qC g)}
    {hN : Quasicategory (leftModuleOfFunctor qD gD)}
    {R : leftModuleOfFunctor qD gD ⟶ leftModuleOfFunctor qC g}
    {a : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (ha : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN⟩) (toAlgebra qC g) (toAlgebra qD gD) a)
    (hR : SSet.PreservesSmallColimits.{w} ha.2.1.underlying)
    -- colimits and tensor products
    (hDK : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (deltaUnderlying 1 qD : SSet.{u}))
    {Q : (deltaUnderlying 1 qD : SSet.{u}) ⊗ (deltaUnderlying 1 qD : SSet.{u}) ⟶
      (deltaUnderlying 1 qD : SSet.{u})} (hQ : IsMonoidalProduct qD Q)
    (hQc : ∀ K, SSet.PreservesSmallColimits.{w} (lift (𝟙 _) (SSet.const K) ≫ Q))
    {G : (⟨_, hD₀⟩ : QCat.{u}) ⟶ ⟨_, hC₀⟩}
    (adj : InfinityCat.Adjunction (ObjectProperty.homMk (fibreMap hC hhC.1 (NDelta.corolla 1)) :
      (⟨_, hC₀⟩ : QCat.{u}) ⟶ ⟨_, hD₀⟩) G)
    -- restriction of scalars
    {e : B ⟶ B} (he : e = 𝟙 B) {t : leftModuleOfFunctor qB f ⟶ leftModuleOfFunctor qB e}
    (ht : t ≫ arrow qB e = arrow qB f) {m : leftModuleOfFunctor qD gD ⟶ leftModuleOfFunctor qD hB}
    (hm : m ≫ arrow qD hB = arrow qD gD)
    {J : (cocontinuousLinearFunctors.{w} qB (toAlgebra qB e) (toAlgebra qD hB) : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qD gD)}
    (hJ : J ≫ Subcomplex.ι _ ≫ (ihom _).map m =
      Subcomplex.ι _ ≫ (MonoidalClosed.pre t).app _) {Φ}
    (hΦ : IsIntegralTransform.{w} p qB f g hB hC hhC.1 Φ) :
    ∃ T, IsEquivalence T ∧ AreNaturallyEquivalent Φ
      (T ≫ J ≫ cocontinuousPostcomposition.{w} (r := toAlgebra qB f) ha.2.1 hR) := by
  subst he hgD
  have hgD : IsMonoidalFunctor p qD (g ≫ hC) :=
    ⟨hg.comp_proj hhC, fun e he => hhC.2 _ (hg.2 e he)⟩
  obtain ⟨T, hT, hTe⟩ := exists_transform_id hqB hqD hhB hBc hDK hQ hQc
  refine ⟨T, hTe, ?_⟩
  have ht' : t ≫ arrow qB (𝟙 B) = arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map (𝟙 B) := by
    rw [ht, CategoryTheory.Functor.map_id, Category.comp_id]
  have hval := IsLinearAdjunction.isRightAdjointValue hp hqC hqD hg hhC hφ ha
  have hL : cocontinuousPostcomposition.{w} (r := toAlgebra qB f) ha.2.1 hR ≫ Subcomplex.ι _ =
      Subcomplex.ι _ ≫ (ihom _).map R := rfl
  have hT' : IsIntegralTransform p qB f g hB (hC ≫ 𝟙 _)
      ((congrArg (· ≫ qD) (Category.comp_id hC)).trans hhC.1)
      ((T ≫ J) ≫ cocontinuousPostcomposition.{w} (r := toAlgebra qB f) ha.2.1 hR) :=
    isIntegralTransform_comp hp hqC hqD hqD hg hhC hφ a.ι₀_counit a.ι₁_counit ha.2.2.2.1 hval _
      ⟨hC₀, hD₀, G.hom, by
        have e : fibreMap (hC ≫ 𝟙 _) ((congrArg (· ≫ qD) (Category.comp_id hC)).trans hhC.1)
            (NDelta.corolla.{u} 1) = fibreMap hC hhC.1 (NDelta.corolla 1) :=
          (cancel_mono (fibre qD (NDelta.corolla.{u} 1)).ι).1
            (congrArg ((fibre qC (NDelta.corolla.{u} 1)).ι ≫ ·) (Category.comp_id hC))
        rw [e]
        exact ⟨adj⟩⟩
      (isIntegralTransform_of_restricted ht' hm hf hgD hhB (by simp) hfg (Category.id_comp _)
        hT ((Category.assoc _ _ _).trans (congrArg (T ≫ ·) hJ)))
      ((Category.assoc _ _ _).trans (congrArg ((T ≫ J) ≫ ·) hL))
  have key : ∀ {c : C ⟶ D} (h : c ≫ qD = qC)
      (Ψ : (deltaUnderlying 1 qD : SSet.{u}) ⟶ cocontinuousLinearFunctors.{w} p
        (toAlgebra qB f) (toAlgebra qC g)), c = hC →
      IsIntegralTransform p qB f g hB c h Ψ → AreNaturallyEquivalent Φ Ψ := by
    rintro c h Ψ rfl hΨ
    exact hΦ.areNaturallyEquivalent hp hqB hqC hqD hΨ
  exact (congrArg (AreNaturallyEquivalent Φ) (Category.assoc _ _ _)).mp
    (key _ _ (Category.comp_id hC) hT')

end FurtherTheorems.PerfectTransforms
