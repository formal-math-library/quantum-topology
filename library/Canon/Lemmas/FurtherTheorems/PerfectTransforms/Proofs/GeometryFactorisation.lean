import Canon.Lemmas.FurtherTheory.QCModule.ModulePullback
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryPoints
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.LocalValues
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.TransformFactorisation
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.TransformTarget

/-!
# Integral transforms along perfect morphisms as restricted free functors

Let `f : X ⟶ Y` be a map of prestacks over a commutative ring whose fibre products with affine
schemes are perfect stacks, and let `g : X' ⟶ Y` be any map.  The integral transform of a kernel on
the fibre product is the functor of tensor products with the kernel, linear over sheaves on `X`,
with its scalars restricted to sheaves on `Y` and followed by pushforward.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_scalarRestriction`: restriction of scalars.
* `FurtherTheorems.PerfectTransforms.exists_transform_factorisation`: the factorisation.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsPresentable IsCompactlyGenerated
open InfinityCat InfinityCat.leftModuleOfFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack IntegralKernel

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] {X X' Y : Prestack k} {f : X ⟶ Y}
  {s : leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ⟶
    leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback (𝟙 X))}
  (hsa : s ≫ arrow _ _ = arrow _ _)

include hsa

/-- **Restriction of scalars** of linear functors out of sheaves on `X`. -/
theorem exists_scalarRestriction (hs : s ≫ toAlgebra _ _ = toAlgebra _ _ ≫ qcMonoidalPullback f)
    {T : Prestack k} (t : T ⟶ X) :
    ∃ J : (linearQC (𝟙 X) t : SSet.{u + 1}) ⟶ linearQC f (t ≫ f),
      IsRestrictedFamily s (qcRestriction t f) (𝟙 _) J := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  obtain ⟨J, hJ⟩ := exists_restriction (hδ X) (hδ Y) (hδ X) (hδ X) (hδ T) (hm (𝟙 X)) (hm f) (hm t)
    (hm f) (IsMonoidalFunctor.id _) (hm (t ≫ f)) hs
    (by rw [hsa, CategoryTheory.Functor.map_id, Category.comp_id]) (qcRestriction_toAlgebra f t)
    (qcRestriction_arrow f t) (qcMonoidalPullback_comp t f).symm
    (preservesSmallColimits_fibreMap_id _)
  exact ⟨J, hJ.trans (Category.id_comp _).symm⟩

/-- **The factorisation of integral transforms along perfect morphisms.** -/
theorem exists_transform_factorisation
    (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))
    (g : X' ⟶ Y)
    {J : (linearQC (𝟙 X) (fibreProduct.fst f g) : SSet.{u + 1}) ⟶
      linearQC f (fibreProduct.fst f g ≫ f)}
    (hJ : IsRestrictedFamily s (qcRestriction (fibreProduct.fst f g) f) (𝟙 _) J) :
    ∃ (φ : leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g)) ⟶
        leftModuleOfFunctor (associativeMonoidal (qcProj (fibreProduct f g)))
          (qcMonoidalPullback (fibreProduct.fst f g ≫ f)))
      (_ : φ ≫ arrow _ _ = arrow _ _ ≫ (ihom (Δ[1] : SSet.{u + 1})).map
        (qcMonoidalPullback (fibreProduct.toPathReplacement f g)))
      (hM : Quasicategory (leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g))))
      (hN : Quasicategory (leftModuleOfFunctor (associativeMonoidal (qcProj (fibreProduct f g)))
          (qcMonoidalPullback (fibreProduct.fst f g ≫ f))))
      (R : leftModuleOfFunctor (associativeMonoidal (qcProj (fibreProduct f g)))
          (qcMonoidalPullback (fibreProduct.fst f g ≫ f)) ⟶
        leftModuleOfFunctor (associativeMonoidal (qcProj (pathReplacement g)))
          (qcMonoidalPullback (pathReplacement.proj g)))
      (a : InfinityCat.Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN⟩) (ObjectProperty.homMk φ)
        (ObjectProperty.homMk R))
      (ha : IsLinearAdjunction (associativeMonoidal (qcProj Y)) (M := ⟨_, hM⟩) (N := ⟨_, hN⟩)
        (toAlgebra _ _) (toAlgebra _ _) a)
      (_ : SSet.PreservesSmallColimits.{u} ha.1.underlying)
      (hR : SSet.PreservesSmallColimits.{u} ha.2.1.underlying),
      ∀ Φ, IsKernelTransform f g Φ → ∃ T, InfinityCat.IsEquivalence T ∧
        AreNaturallyEquivalent Φ (T ≫ J ≫ cocontinuousPostcomposition.{u} ha.2.1 hR) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  have := quasicategory_nDelta_one.{u + 1}
  have : ∀ U : Prestack k,
      Quasicategory (deltaUnderlying 1 (associativeMonoidal (qcProj U)) : SSet.{u + 1}) := fun U =>
    have := (hδ U).isCoCartesianFibration.1
    quasicategory_fibre _ _
  obtain ⟨hK, Q, hQ, hQc⟩ := exists_monoidalProduct (C := qcMonoidal hq (fibreProduct f g))
    (qc_stable_cocomplete hq _).2.1 (preservesColimitsInEachVariable_qc hq hmod _)
  obtain ⟨G, adj, hG, hpf⟩ := exists_qcPushforward_toPathReplacement hq f hf g
  obtain ⟨G', ⟨adj'⟩⟩ := exists_isPushforward hq _ adj
  have hfg : qcMonoidalPullback f ≫ qcMonoidalPullback (fibreProduct.fst f g) =
      qcMonoidalPullback (pathReplacement.proj g) ≫
        qcMonoidalPullback (fibreProduct.toPathReplacement f g) := by
    rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp, fibreProduct.toPathReplacement_proj]
  have hgD : qcMonoidalPullback (pathReplacement.proj g) ≫
      qcMonoidalPullback (fibreProduct.toPathReplacement f g) =
        qcMonoidalPullback (fibreProduct.fst f g ≫ f) := by
    rw [← hfg, qcMonoidalPullback_comp]
  have key := exists_moduleMap_rightAdjoint_of_projectionFormula
    (A := qcMonoidal hq Y) (C := qcMonoidal hq (pathReplacement g))
    (E := qcMonoidal hq (fibreProduct f g))
    (hC := qcMonoidalPullback (fibreProduct.toPathReplacement f g))
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))
    (Limits.pullback.lift_fst _ _ _) (hm (pathReplacement.proj g)) (hm _) adj hG hpf
  rw [hgD] at key
  obtain ⟨φ, hφ, hM, hN, R, a, ha, hR⟩ := key
  have hT := fun {U : Prestack k} (e : U ⟶ Y) =>
    ((hm e).isLeftTensored_module (hδ Y) (hδ U)).isCoCartesianFibration.1
  have := hT (pathReplacement.proj g)
  have := hT (fibreProduct.fst f g ≫ f)
  obtain ⟨a₀⟩ := ha.nonempty_underlyingAdjunction (hM := quasicategory_fibre _ _)
    (hN := quasicategory_fibre _ _)
  refine ⟨φ, hφ, hM, hN, R, a, ha, fun K _ q c hq => a₀.mapsToColimit hq, hR, fun Φ hΦ => ?_⟩
  exact exists_isEquivalence_comp (hδ Y) (hδ X) (hδ _) (hδ _) (hm f) (hm (pathReplacement.proj g))
    (hm (fibreProduct.fst f g)) (hm _) hfg hgD
    (preservesSmallColimits_qcMonoidalPullback_of_commRing _) hφ ha hR hK hQ hQc.1 adj'
    (FurtherTheory.associativeFunctor_qcPullback_id X) hsa (qcRestriction_arrow _ _)
    (hJ.trans (Category.id_comp _)) hΦ

end FurtherTheorems.PerfectTransforms
