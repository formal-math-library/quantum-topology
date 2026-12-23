import Canon.Lemmas.FurtherTheory.ExteriorProduct.Extension

/-!
# Tensor products of algebras over the one-object category

For symmetric monoidal functors `jB : B ⟶ T` and `jC : C ⟶ T` the exterior product over the
one-object category exhibits `T` as the tensor product of `B` and `C` over it exactly when
`(b, c) ↦ jB b ⊗ jC c` exhibits `T` as the tensor product of the two infinity-categories.

## Main results

* `FurtherTheory.ExteriorProduct.isStableRelativeTensor_iff_of_isTensorProduct`
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace FurtherTheory.ExteriorProduct

/-- An equivalence of the targets keeps tensor products over `A`. -/
theorem isStableRelativeTensor_comp {A M N T T' : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1}
    {r : M ⟶ A} {l : N ⟶ A} {P : Limits.pullback r l ⟶ T} (hP : IsStableRelativeTensor.{w} p r l P)
    {α : T ⟶ T'} (hα : InfinityCat.IsEquivalence α) : IsStableRelativeTensor.{w} p r l (P ≫ α) := by
  obtain ⟨_, _, β, h₁, h₂⟩ := id hα
  have hβ : InfinityCat.IsEquivalence β := ⟨inferInstance, inferInstance, _, h₂.symm, h₁.symm⟩
  exact hP.comp_equivalence (hα.isPresentable_iff.1 hP.1.2)
    (isStableCategory_of_isEquivalence hα hP.2.1) hα.preservesSmallColimits
    hβ.preservesSmallColimits h₁ h₂

variable {A B C T U V : SSet.{w + 1}} {qA : A ⟶ NFin} {qB : B ⟶ NFin} {qC : C ⟶ NFin}
  {qT : T ⟶ NFin} [IsIso (associativeMonoidal qA)] [IsSymmetricMonoidal qB]
  [IsSymmetricMonoidal qC] [hqT : IsSymmetricMonoidal qT] {f : A ⟶ B} {g : A ⟶ C} {jB : B ⟶ T}
  {jC : C ⟶ T}

/-- **Tensor products of algebras over the one-object category.**  Let `H` be the functor
`(b, c) ↦ jB b ⊗ jC c`, for any models `U` and `V` of the infinity-categories underlying `B` and
`C`.  The exterior product exhibits `T` as the tensor product of `B` and `C` over the one-object
category exactly when `H` exhibits `T` as the tensor product of `U` and `V`. -/
theorem isStableRelativeTensor_iff_of_isTensorProduct (hf : f ≫ qB = qA) (hg : g ≫ qC = qA)
    (hjB : jB ≫ qT = qB) (hjC : jC ≫ qT = qC)
    {P : functorBar (associativeMonoidal qB) (associativeMonoidal qC)
      (associativeFunctor f hf) (associativeFunctor g hg) ⟶
        (deltaUnderlying 1 (associativeMonoidal qT) : SSet.{w + 1})}
    (hP : IsExteriorProduct (associativeMonoidal qB) (associativeMonoidal qC)
      (associativeMonoidal qT) (associativeFunctor f hf) (associativeFunctor g hg)
      (associativeFunctor jB hjB) (associativeFunctor jC hjC) (associativeMonoidal qA) P)
    {ν : (underlying qT : SSet.{w + 1}) ⊗ (underlying qT : SSet.{w + 1}) ⟶ underlying qT}
    (hν : SymmetricMonoidalInfinityCategory.IsTensorProduct ⟨T, qT, hqT⟩ ν)
    {F : (underlying qB : SSet.{w + 1}) ⟶ U} {G : (underlying qC : SSet.{w + 1}) ⟶ V}
    (hF : InfinityCat.IsEquivalence F) (hG : InfinityCat.IsEquivalence G)
    {H : U ⊗ V ⟶ (underlying qT : SSet.{w + 1})} (hH : AreNaturallyEquivalent
      ((fibreMap jB hjB (NFin.pt 1) ⊗ₘ fibreMap jC hjC (NFin.pt 1)) ≫ ν) ((F ⊗ₘ G) ≫ H)) :
    IsStableRelativeTensor.{w} (associativeMonoidal qA)
        (rightModuleOfFunctor.toAlgebra (associativeMonoidal qB) (associativeFunctor f hf))
        (leftModuleOfFunctor.toAlgebra (associativeMonoidal qC) (associativeFunctor g hg)) P ↔
      IsStableTensorProduct.{w} H := by
  have hp := isDeltaMonoidal_of_isIso (associativeMonoidal qA)
  have hqB := isDeltaMonoidal_associativeMonoidal qB
  have hqC := isDeltaMonoidal_associativeMonoidal qC
  have hα := isEquivalence_associativeUnderlying qT
  have := isIso_associativeUnderlying qT
  obtain ⟨_, _, -⟩ := id hα
  obtain ⟨hr, R, hR, hRe⟩ := exists_isEquivalence_rightModuleOfFunctor hp hqB hP.1
  obtain ⟨L, hL, hLe⟩ := exists_isEquivalence_tensoredUnderlying_source hp hqC hP.2.1.1
  have hι {D : SSet.{w + 1}} {qD : D ⟶ NDelta.{w + 1} 1} {d : D ⟶ associativeMonoidalTotal qT}
      (hd : d ≫ associativeMonoidal qT = qD) :
      fibreMap d hd (NDelta.corolla 1) ≫ (deltaUnderlying 1 (associativeMonoidal qT)).ι =
        (deltaUnderlying 1 qD).ι ≫ d := Subcomplex.lift_ι _ _
  have hB' : associativeFunctor jB hjB ≫ associativeMonoidal qT = associativeMonoidal qB :=
    Limits.pullback.lift_snd _ _ _
  have hC' : associativeFunctor jC hjC ≫ associativeMonoidal qT = associativeMonoidal qC :=
    Limits.pullback.lift_snd _ _ _
  have h := (value_barEnds hν.isMonoidalProduct hP (b := R ≫ fibreMap _ hB' (NDelta.corolla 1))
    (c := L ≫ fibreMap _ hC' (NDelta.corolla 1))
    (by rw [Category.assoc, hι, reassoc_of% hR])
    (by rw [Category.assoc, hι, reassoc_of% hL])).symm.comp_right (associativeUnderlying qT)
  have h' := hH.comp_left (barEnds (associativeMonoidal qA)
    (rightModuleOfFunctor.toAlgebra (associativeMonoidal qB) (associativeFunctor f hf))
    (leftModuleOfFunctor.toAlgebra (associativeMonoidal qC) (associativeFunctor g hg)) ≫
      (R ≫ associativeUnderlying qB ⊗ₘ L ≫ associativeUnderlying qC))
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, tensorHom_comp_tensorHom_assoc,
    fibreMap_associativeFunctor] at h h'
  have key := isStableRelativeTensor_iff_isStableTensorProduct.{w} hr
    (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hqC hP.2.1)
    (hRe.comp ((isEquivalence_associativeUnderlying qB).comp hF))
    (hLe.comp ((isEquivalence_associativeUnderlying qC).comp hG)) (by
      rw [Category.assoc]
      exact h.trans h')
  refine ⟨fun hPu => (key.1 (isStableRelativeTensor_comp hPu hα)).2, fun hHu => ?_⟩
  have := isStableRelativeTensor_comp (key.2 ⟨fun e he => isInvertibleEdge_of_edge_eq
    (f := (Edge.mk' (P.app _ e)).map (associativeUnderlying qT)) rfl
      ((isInvertibleEdge_app (isDeltaMonoidal_associativeMonoidal qT) hp.isCoCartesianFibration
        hqB.isCoCartesianFibration hqC.isCoCartesianFibration hP he).map _), hHu⟩)
    (isEquivalence_of_isIso (inv (associativeUnderlying qT)))
  rwa [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at this

end FurtherTheory.ExteriorProduct
