import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryInduced
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometrySquares
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.KernelPushforward
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.LinearAdjoint

/-!
# Integral transforms of pushed forward kernels along perfect morphisms

Let `f : X ⟶ Y` be a map of prestacks over a commutative ring whose fibre products with affine
schemes are perfect stacks, let `g : X' ⟶ Y` be any map and let `d` be a map to the fibre product
of `f` and `g` with the same property as `f`.  The transform of the pushforward of a kernel along
`d` is the transform of the kernel for the composites of `d` with the projections.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_monoidalProduct`: colimits and products.
* `FurtherTheorems.PerfectTransforms.exists_isPushforward`: pushforward of kernels.
* `FurtherTheorems.PerfectTransforms.exists_transform_qcPushforward`: the transform.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsPresentable IsCompactlyGenerated
open InfinityCat InfinityCat.leftModuleOfFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack IntegralKernel

namespace FurtherTheorems.PerfectTransforms

/-- The monoidal infinity-category of a cocomplete symmetric monoidal one whose tensor products
preserve small colimits in each variable is cocomplete and has such a product. -/
theorem exists_monoidalProduct {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : SSet.IsCocomplete.{w} (underlying C.proj : SSet.{u}))
    (hT : ∀ T, C.IsTensorProduct T → PreservesColimitsInEachVariable.{w} T) :
    (∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u})) ∧
    ∃ P, IsMonoidalProduct (associativeMonoidal C.proj) P ∧
      PreservesColimitsInEachVariable.{w} P := by
  obtain ⟨T, hTT⟩ := C.exists_isTensorProduct_of_isPresentable
  have := C.isSymmetricMonoidal
  have := (isDeltaMonoidal_associativeMonoidal C.proj).isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have := (underlyingQCat C).property
  have hQ : Quasicategory (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) :=
    quasicategory_fibre _ _
  have := isIso_associativeUnderlying C.proj
  have hi := (isEquivalence_of_isIso (associativeUnderlying C.proj)).preservesSmallColimits
  have hj := (isEquivalence_of_isIso (inv (associativeUnderlying C.proj))).preservesSmallColimits
  exact ⟨fun K hK => HasColimitsOfShape.of_iso (asIso (associativeUnderlying C.proj)).symm
    (hasColimitsOfShape_of_isCocomplete hC hK), _, hTT.isMonoidalProduct,
      ((hT T hTT).comp hj).tensorHom_comp hi hi⟩

variable {k : Type u} [CommRing k]

/-- Pushforward along a map with perfect fibres exists on monoidal infinity-categories. -/
theorem exists_isPushforward (hq : IsCoCartesianFamily (simplicialModuleFamilyProj k))
    {U V : Prestack k} (e : U ⟶ V)
    {G₀ : underlyingQCat (qcMonoidal hq U) ⟶ underlyingQCat (qcMonoidal hq V)}
    (adj₀ : InfinityCat.Adjunction
      (underlyingFunctor (isSymmetricMonoidalFunctor_qcPullback hq e)) G₀)
    [hV₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj V)) : SSet.{u + 1})]
    [hU₀ : Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj U)) : SSet.{u + 1})] :
    ∃ G : (⟨_, hU₀⟩ : QCat.{u + 1}) ⟶ ⟨_, hV₀⟩,
      Nonempty (InfinityCat.Adjunction (ObjectProperty.homMk (kernelPullback e) :
        (⟨_, hV₀⟩ : QCat.{u + 1}) ⟶ ⟨_, hU₀⟩) G) :=
  let ⟨G, hG, _⟩ := exists_adjunction_corolla.{u} (C := qcMonoidal hq V) (D := qcMonoidal hq U)
    (isSymmetricMonoidalFunctor_qcPullback hq e) (qcMonoidalPullback_proj _)
    (Limits.pullback.lift_fst _ _ _) adj₀
  ⟨G, hG⟩

variable {X Y X' E : Prestack k} {f : X ⟶ Y}
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))
  {g : X' ⟶ Y} (d : E ⟶ fibreProduct f g)
  (hd : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ fibreProduct f g),
    IsPerfectQC (fibreProduct a d))

include hf hd in
/-- **The transform of a kernel pushed forward along a map with perfect fibres.** -/
theorem exists_transform_qcPushforward {Φ} (hΦ : IsKernelTransform f g Φ)
    (h : (qcMonoidalPullback (fibreProduct.toPathReplacement f g) ≫ qcMonoidalPullback d) ≫
      associativeMonoidal (qcProj E) = associativeMonoidal (qcProj (pathReplacement g))) :
    ∃ G Ψ, IsPushforward d G ∧
      IsIntegralTransform.{u} (associativeMonoidal (qcProj Y)) (associativeMonoidal (qcProj X))
        (qcMonoidalPullback f) (qcMonoidalPullback (pathReplacement.proj g))
        (qcMonoidalPullback (fibreProduct.fst f g) ≫ qcMonoidalPullback d)
        (qcMonoidalPullback (fibreProduct.toPathReplacement f g) ≫ qcMonoidalPullback d) h Ψ ∧
      AreNaturallyEquivalent (G ≫ Φ) Ψ := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  let hc := fun {U V : Prestack k} (e : U ⟶ V) =>
    preservesSmallColimits_qcMonoidalPullback_of_commRing e
  let hs := fun {U V : Prestack k} (e : U ⟶ V) => isSymmetricMonoidalFunctor_qcPullback hq e
  have := quasicategory_nDelta_one.{u + 1}
  have : ∀ U : Prestack k,
      Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj U)) : SSet.{u + 1}) := fun U =>
    have := (hδ U).isCoCartesianFibration.1
    quasicategory_fibre _ _
  have hcoc := fun U : Prestack k => exists_monoidalProduct (C := qcMonoidal hq U)
    (qc_stable_cocomplete hq U).2.1 (preservesColimitsInEachVariable_qc hq hmod U)
  obtain ⟨G₁, adj₁, hG₁, hpf₁⟩ := exists_qcPushforward_toPathReplacement hq f hf g
  obtain ⟨G₂, adj₂, hG₂, hpf₂⟩ := exists_qcPushforward_of_perfect_fibres hq d hd
  obtain ⟨G₁', ⟨adj₁'⟩⟩ := exists_isPushforward hq _ adj₁
  obtain ⟨G, ⟨adj⟩⟩ := exists_isPushforward hq _ adj₂
  obtain ⟨φ, hφ, hM, hN, R, a, ha, hR⟩ := exists_moduleMap_rightAdjoint_of_projectionFormula
    (A := qcMonoidal hq Y) (C := qcMonoidal hq (pathReplacement g))
    (E := qcMonoidal hq (fibreProduct f g)) (hs (fibreProduct.toPathReplacement f g))
    (Limits.pullback.lift_fst _ _ _) (hm (pathReplacement.proj g)) (hm _) adj₁ hG₁ hpf₁
  obtain ⟨ψ, hψ, hM', hN', R', r, hr, hR'⟩ := exists_moduleMap_rightAdjoint_of_projectionFormula
    (A := qcMonoidal hq (fibreProduct f g)) (C := qcMonoidal hq (fibreProduct f g))
    (E := qcMonoidal hq E) (hs d) (Limits.pullback.lift_fst _ _ _) (IsMonoidalFunctor.id _) (hm d)
    adj₂ hG₂ hpf₂
  obtain ⟨hW, Q, hQ, hQc⟩ := hcoc (fibreProduct f g)
  obtain ⟨hE, P, hP, hPc⟩ := hcoc E
  obtain ⟨Ψ, hΨ, hGΨ⟩ := exists_transform_pushforward (hδ Y) (hδ X) (hδ (pathReplacement g))
    (hδ (fibreProduct f g)) (hδ E) (hm f) (hm (pathReplacement.proj g)) (hm _) (hm _) (hm d)
    (hc _) (hc d) hφ ha hR hψ hr hR' hW hQ hQc.1 hE hP hPc.1 adj₁' adj hΦ h
  exact ⟨G.hom, Ψ, ⟨inferInstance, inferInstance, ⟨adj⟩⟩, hΨ, hGΨ⟩

end FurtherTheorems.PerfectTransforms
