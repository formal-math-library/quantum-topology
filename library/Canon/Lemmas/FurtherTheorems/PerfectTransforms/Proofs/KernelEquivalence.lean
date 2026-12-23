import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryDescent
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GeometryKept
import Canon.Lemmas.FurtherTheorems.PerfectTransforms.Proofs.GluedUniversalArrows

/-!
# Integral transforms along perfect morphisms are equivalences

Let `f : X ⟶ Y` be a map of prestacks over a commutative ring whose fibre products with affine
schemes are perfect stacks, where `Y` has affine diagonal.  For every map `g : X' ⟶ Y`, integral
transforms are an equivalence from sheaves on the fibre product of `f` and `g` to
colimit-preserving functors between sheaves that are linear over sheaves on `Y`.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, Section 4.3.

## Main results

* `FurtherTheorems.PerfectTransforms.isEquivalence_of_isKernelTransform`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp fibreMap
  IsPresentable IsCompactlyGenerated
open InfinityCat InfinityCat.leftModuleOfFunctor InfinityCat.SymmetricMonoidalInfinityCategory
open DerivedGeometry DerivedGeometry.Prestack IntegralKernel

namespace FurtherTheorems.PerfectTransforms

variable {k : Type u} [CommRing k] {X X' Y : Prestack k} {f : X ⟶ Y}
  (hf : ∀ (A : (animatedAlgebras k) _⦋0⦌) (a : Spec A ⟶ Y), IsPerfectQC (fibreProduct a f))
  (hY : HasAffineDiagonal Y.proj)

include hf hY

/-- Restriction of linearity has stable universal arrows for affine targets. -/
theorem hasStableUniversalArrows_of_hasInitialPoint
    {s : leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback f) ⟶
      leftModuleOfFunctor (associativeMonoidal (qcProj X)) (qcMonoidalPullback (𝟙 X))}
    (hs : s ≫ toAlgebra _ _ = toAlgebra _ _ ≫ qcMonoidalPullback f)
    (hsa : s ≫ arrow _ _ = arrow _ _) : HasStableUniversalArrows f s HasInitialPoint := by
  rintro T ⟨y, hy⟩ t J hJ F
  have hJ₁ := hJ.trans (Category.id_comp _)
  refine ⟨exists_isUniversalArrow_restriction hf hY hy t hs hsa hJ₁ F, ?_⟩
  rintro T' ⟨y', hy'⟩ t' h ht J' hJ' P Q ⟨_, hφ, hP⟩ ⟨_, hψ, hQ⟩
  exact keepsUniversalArrows_restriction hf hY hy hy' ht hs hsa hJ₁
    (hJ'.trans (Category.id_comp _)) hφ hψ hP hQ F

/-- **Integral transforms along perfect morphisms are equivalences.** -/
theorem isEquivalence_of_isKernelTransform {g : X' ⟶ Y} {Φ} (hΦ : IsKernelTransform f g Φ) :
    InfinityCat.IsEquivalence Φ := by
  obtain ⟨s, hs, hsa⟩ : ∃ s : leftModuleOfFunctor (associativeMonoidal (qcProj X))
      (qcMonoidalPullback f) ⟶ leftModuleOfFunctor (associativeMonoidal (qcProj X))
        (qcMonoidalPullback (𝟙 X)),
      s ≫ toAlgebra _ _ = toAlgebra _ _ ≫ qcMonoidalPullback f ∧ s ≫ arrow _ _ = arrow _ _ := by
    have h := (⟨qcRestriction (𝟙 X) f, qcRestriction_toAlgebra f _, qcRestriction_arrow f _⟩ :
      ∃ s, s ≫ _ = _ ≫ qcMonoidalPullback f ∧ s ≫ _ = _)
    rwa [Category.id_comp] at h
  have := pointSlice.quasicategory_base X'
  have H := (hasStableUniversalArrows_of_hasInitialPoint hf hY hs hsa).glue hs hsa
  exact isEquivalence_of_isUniversalArrow_pullback hf (fun x Φ hΦ =>
    isEquivalence_of_isStronglyInitial hf hY (HomInitial.isStronglyInitial_identity x) _ hΦ) hs hsa
      (fun t _ hJ F => H.exists_isUniversalArrow hs t hJ F) hΦ

end FurtherTheorems.PerfectTransforms
