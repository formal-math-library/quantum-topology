import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.TransformPushforward

/-!
# Integral transforms along perfect morphisms: existence and change of the target

Let `f : X ⟶ Y` be a map of prestacks over a commutative ring whose fibre products with affine
schemes are perfect stacks.  For every map `g : X' ⟶ Y` the integral transform from sheaves on the
fibre product to linear functors exists, and following the functor of a kernel by pullback along a
map `v : X'' ⟶ X'` over `Y` gives the functor of the pulled back kernel.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.exists_isKernelTransform`: existence.
* `FurtherTheorems.PerfectTransforms.exists_commutesWithPostcomposition`: naturality in the target.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsPresentable IsCompactlyGenerated
open InfinityCat InfinityCat.leftModuleOfFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack IntegralKernel

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] {X X' X'' Y : Prestack k} {f : X ⟶ Y}
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))

include hf

/-- **Integral transforms along perfect morphisms exist.** -/
theorem exists_isKernelTransform (g : X' ⟶ Y) : ∃ Φ, IsKernelTransform f g Φ := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have hmod := isCompatibleWithColimitsOfShape_familyFibreProj_simplicialModuleFamilyProj (k := k)
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  obtain ⟨G, adj, hG, hpf⟩ := exists_qcPushforward_toPathReplacement hq f hf g
  obtain ⟨φ, hφ, hM, hN, R, a, ha, hR⟩ := exists_moduleMap_rightAdjoint_of_projectionFormula
    (A := qcMonoidal hq Y) (C := qcMonoidal hq (pathReplacement g))
    (E := qcMonoidal hq (fibreProduct f g))
    (isSymmetricMonoidalFunctor_qcPullback hq (fibreProduct.toPathReplacement f g))
    (Limits.pullback.lift_fst _ _ _) (hm (pathReplacement.proj g)) (hm _) adj hG hpf
  obtain ⟨hE, P, hP, hPc⟩ := exists_monoidalProduct (C := qcMonoidal hq (fibreProduct f g))
    (qc_stable_cocomplete hq _).2.1 (preservesColimitsInEachVariable_qc hq hmod _)
  obtain ⟨Φ, hΦ, -⟩ := exists_isIntegralTransform_of_linearAdjunction (hδ Y) (hδ X) (hδ _) (hδ _)
    (hm f) (hm (pathReplacement.proj g)) (hm (fibreProduct.fst f g)) (hm _)
    (by rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp,
      fibreProduct.toPathReplacement_proj]) hφ ha hR
    (preservesSmallColimits_qcMonoidalPullback_of_commRing _) hE hP hPc.1
  exact ⟨Φ, hΦ⟩

/-- **Integral transforms along perfect morphisms are natural in the target.** -/
theorem exists_commutesWithPostcomposition {g : X' ⟶ Y} {g' : X'' ⟶ Y} (v : X'' ⟶ X')
    (h : v ≫ g = g') {Φ} (hΦ : IsKernelTransform f g Φ) {Φ'} (hΦ' : IsKernelTransform f g' Φ') :
    ∃ S, IsInducedModuleMap _ _ _ _ (qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)) S ∧
      CommutesWithPostcomposition S (kernelPullback (fibreProduct.mapRight f v h)) Φ Φ' := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  let hδ := fun U : Prestack k =>
    have := isSymmetricMonoidal_qcProj hq U
    isDeltaMonoidal_associativeMonoidal (qcProj U)
  let hm := fun {U V : Prestack k} (e : U ⟶ V) => isMonoidalFunctor_qcMonoidalPullback hq e
  have hgv : qcMonoidalPullback (pathReplacement.proj g) ≫
      qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h) =
        qcMonoidalPullback (pathReplacement.proj g') := by
    rw [← qcMonoidalPullback_comp, fibreProduct.mapRight_proj]
  obtain ⟨S, hS⟩ : ∃ S, IsInducedModuleMap (associativeMonoidal (qcProj (pathReplacement g)))
      (associativeMonoidal (qcProj (pathReplacement g')))
      (qcMonoidalPullback (pathReplacement.proj g)) (qcMonoidalPullback (pathReplacement.proj g'))
      (qcMonoidalPullback (fibreProduct.mapRight (𝟙 Y) v h)) S := by
    obtain ⟨S, hS, hSa⟩ := (hm (fibreProduct.mapRight (𝟙 Y) v h)).exists_moduleMap
      (qcMonoidalPullback (pathReplacement.proj g))
    rw [← hgv]
    exact ⟨S, hS, hSa⟩
  refine ⟨S, hS, IsIntegralTransform.commutesWithPostcomposition (hδ Y) (hδ X) (hδ _) (hδ _)
    (hδ _) (hδ _) (hm _) (hm (fibreProduct.mapRight f v h)) hgv ?_ ?_
    (preservesSmallColimits_qcMonoidalPullback_of_commRing _)
    (fun c e he => isRightAdjointValue_mapRight hq f hf v h he) hS rfl hΦ hΦ'⟩
  · rw [← qcMonoidalPullback_comp, fibreProduct.mapRight_fst]
  · rw [← qcMonoidalPullback_comp, ← qcMonoidalPullback_comp,
      fibreProduct.toPathReplacement_mapRight]

end FurtherTheorems.PerfectTransforms
