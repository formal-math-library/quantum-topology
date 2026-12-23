import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.DerivedPointModel
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.GroundLocalSystem
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ModelsAssembly
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.TransformSheaves
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive

/-!
# The kernel functor in rank one

In rank one some Poincaré bundle `P` makes the plain functor `M ↦ p_*(q^* M ⊗ P)` from sheaves
on the local systems to crystals on the Picard stack an equivalence.  Products of such kernels
give the transform of a split torus.

See more: Laumon, *Transformation de Fourier généralisée*, Theorem 3.2.1 and §6;
Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `LanglandsTheory.exists_kernel_of_fourierTransform`: from a transform that is an equivalence.
* `LanglandsTheory.exists_kernel_isEquivalence_rankOne`: for every curve.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry DerivedGeometry InfinityCat ClassicalLanglands
open LanglandsStatement LanglandsStatement.RankOne
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace LanglandsTheory

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **The kernel of a transform that is an equivalence**: its Poincaré bundle makes pullback to
the product, tensor product with it and any right adjoint of pullback from the second factor an
equivalence. -/
theorem exists_kernel_of_fourierTransform [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Z : Prestack k}
    (hLS : Prestack.IsPerfectArtinStack (localSystems X Z))
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌}
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    {F : Prestack.tensoredQCoh (localSystems X Z) ⟶
      Prestack.tensoredQCoh (picardPrestack X).deRham}
    (hF : HasPoincareKernel L a m F)
    (h : IsLinearFunctor (associativeMonoidal (Prestack.pointMonoidal k))
      (Prestack.tensoredQCohAlgebra (localSystems X Z))
      (Prestack.tensoredQCohAlgebra (picardPrestack X).deRham) F)
    (he : InfinityCat.IsEquivalence h.underlying) :
    let W := localSystems X Z
    let D := (picardPrestack X).deRham
    ∃ P, HasPoincareLaws L a m P ∧
      ∀ {G : underlyingQCat (Prestack.qcohMonoidal hq (Prestack.prod W D)) ⟶
          underlyingQCat (Prestack.qcohMonoidal hq D)}
        (_ : InfinityCat.Adjunction (underlyingFunctor (C := Prestack.qcohMonoidal hq D)
          (D := Prestack.qcohMonoidal hq (Prestack.prod W D))
          (Prestack.isSymMonFunctor_pullback hq (Prestack.prod.snd W D))) G)
        {T : (underlying (Prestack.qcohMonoidal hq (Prestack.prod W D)).proj : SSet.{u + 1}) ⊗
            underlying (Prestack.qcohMonoidal hq (Prestack.prod W D)).proj ⟶
          underlying (Prestack.qcohMonoidal hq (Prestack.prod W D)).proj}
        (_ : (Prestack.qcohMonoidal hq (Prestack.prod W D)).IsTensorProduct T),
        InfinityCat.IsEquivalence
          (Prestack.underlyingPullback (Prestack.prod.fst W D) ≫
            (lift (𝟙 _) (SSet.const P) ≫ T) ≫ G.hom) := by
  intro W D
  obtain ⟨Φ, K, hΦ, hP, hK⟩ := hF
  refine ⟨_, hP, fun {G} adj {T} hT => ?_⟩
  obtain ⟨hD₀, hD⟩ := exists_isPresentable_qcoh_picardPrestack_deRham X
  obtain ⟨_, hE⟩ := Prestack.exists_isPresentable_qcoh_prod hLS hD
  obtain ⟨G', adj', hG'⟩ := Prestack.exists_cocontinuous_pushforward_prodSnd hq hLS D
  have hG : SSet.PreservesSmallColimits.{u} G.hom :=
    preservesSmallColimits_of_areNaturallyEquivalent (fun _ hK' => hD.hasColimitsOfShape hK')
      hG' (adj'.areNaturallyEquivalent_right adj (areNaturallyEquivalent_refl _))
  exact (Prestack.isEquivalence_sheafFunctor W).of_comp_left
    ((he.comp (Prestack.isEquivalence_sheafFunctor D)).of_areNaturallyEquivalent
      (LanglandsSpectral.RK1.areNaturallyEquivalent_sheaf_transform hq hD hE adj hG hT hΦ K h hK))

/-- **The kernel functor in rank one is an equivalence**: for the classifying stack of `𝔾ₘ` with
a generating line bundle, an Abel–Jacobi map and a tensor map, the local systems form a perfect
Artin stack, the crystals on the Picard stack are presentable and some Poincaré bundle on
`LS × Pic_dR` gives an equivalence `M ↦ p_*(q^* M ⊗ P)`. -/
theorem exists_kernel_isEquivalence_rankOne [Quasicategory (DGAlgebra k)]
    (hq : IsCoCartesianFamily (moduleFamilyProj k)) {Z : Prestack k}
    {η : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hη : IsClassifyingStack k (AddMonoidAlgebra k ℤ) η)
    {L : (Prestack.QCoh Z : SSet.{u + 1}) _⦋0⦌} (hL : Prestack.IsGeneratingLineBundle Z L)
    {a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (ha : HasPointValues a)
    {m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory}
    (hm : HasTensorValues m) :
    let W := localSystems X Z
    let D := (picardPrestack X).deRham
    Prestack.IsPerfectArtinStack W ∧
    (∃ h : Quasicategory (Prestack.QCoh D : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (Prestack.QCoh D : SSet.{u + 1}) h) ∧
    ∃ P, HasPoincareLaws L a m P ∧
      ∀ {G : underlyingQCat (Prestack.qcohMonoidal hq (Prestack.prod W D)) ⟶
          underlyingQCat (Prestack.qcohMonoidal hq D)}
        (_ : InfinityCat.Adjunction (underlyingFunctor (C := Prestack.qcohMonoidal hq D)
          (D := Prestack.qcohMonoidal hq (Prestack.prod W D))
          (Prestack.isSymMonFunctor_pullback hq (Prestack.prod.snd W D))) G)
        {T : (underlying (Prestack.qcohMonoidal hq (Prestack.prod W D)).proj : SSet.{u + 1}) ⊗
            underlying (Prestack.qcohMonoidal hq (Prestack.prod W D)).proj ⟶
          underlying (Prestack.qcohMonoidal hq (Prestack.prod W D)).proj}
        (_ : (Prestack.qcohMonoidal hq (Prestack.prod W D)).IsTensorProduct T),
        InfinityCat.IsEquivalence
          (Prestack.underlyingPullback (Prestack.prod.fst W D) ≫
            (lift (𝟙 _) (SSet.const P) ≫ T) ≫ G.hom) := by
  have := CurveBridge.isIntegral X.hom
  have hGm := LanglandsSpectral.isReductive_multiplicative k
  have : Algebra.Smooth k (AddMonoidAlgebra k ℤ) := hGm.1
  have hLS := LanglandsSpectral.isPerfectArtinStack_localSystems (X := X) hGm hη
  obtain ⟨⟨F, hF⟩, hall⟩ :=
    (LanglandsSpectral.RK1.fourierTransform_rankOne_of_parts X
      fun Z ζ hζ p e hv _ hV _ hx hxB o =>
        LanglandsSpectral.RK1.exists_derivedPointModels Z ζ hζ p e hv hV hx hxB o).2.2.2
      Z η hη L hL a ha m hm
  obtain ⟨h, he, -⟩ := hall F hF
  exact ⟨hLS, exists_isPresentable_qcoh_picardPrestack_deRham X,
    exists_kernel_of_fourierTransform hq hLS hF h he⟩

end LanglandsTheory

end
