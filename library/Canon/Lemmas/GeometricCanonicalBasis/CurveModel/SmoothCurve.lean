import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.Etale.Locus
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Smooth.Fiber
import Mathlib.RingTheory.Smooth.Field
import Mathlib.RingTheory.Smooth.Pi
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Normal curves are smooth

Over an algebraically closed field a Dedekind domain of finite type is smooth, because a uniformiser
is an étale coordinate. So the integral closure of the affine line in an étale algebra over its
function field is a smooth curve.

## Main results

* `smooth_of_isDedekindDomain`: Dedekind domains of finite type are smooth.
* `smooth_integralClosure`: the integral closure of the affine line.
-/

universe u

open Polynomial IsLocalRing

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- At a nonzero prime ideal of a Dedekind domain of finite type over an algebraically closed field
a uniformiser is an étale coordinate. -/
theorem exists_isEtaleAt_aeval (K : Type*) {C : Type*} [Field K] [IsAlgClosed K] [CommRing C]
    [IsDedekindDomain C] [Algebra K C] [Algebra.FiniteType K C] (P : Ideal C) [P.IsPrime]
    (hP : P ≠ ⊥) : ∃ s : C, letI := (aeval (R := K) s).toRingHom.toAlgebra
      Algebra.IsEtaleAt K[X] P := by
  have := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain C hP
    (Localization.AtPrime P)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P)
  obtain ⟨⟨s, d⟩, hs⟩ := IsLocalization.surj P.primeCompl ϖ
  have hmax : maximalIdeal (Localization.AtPrime P) = Ideal.span {algebraMap C _ s} := by
    rw [hϖ.maximalIdeal_eq, ← hs, Ideal.span_singleton_eq_span_singleton]
    exact associated_mul_unit_right _ _ (IsLocalization.map_units _ d)
  have hsP : s ∈ P := by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime P) P, hmax]
    exact Ideal.mem_span_singleton_self _
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [map_zero, Ideal.span_singleton_zero] at hmax
    exact IsDiscreteValuationRing.not_a_field _ hmax
  refine ⟨s, ?_⟩
  let := (aeval (R := K) s).toRingHom.toAlgebra
  have hX : algebraMap K[X] C X = s := aeval_X s
  have : IsScalarTower K K[X] C := .of_algebraMap_eq fun c ↦ (aeval_C s c).symm
  have : Algebra.FiniteType K[X] C := .of_restrictScalars_finiteType K K[X] C
  have : Algebra.FinitePresentation K[X] C :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have hPm : P.IsMaximal := ‹P.IsPrime›.isMaximal hP
  let p := P.under K[X]
  have hXp : X ∈ p := by rwa [Ideal.mem_comap, hX]
  have : Module.IsTorsionFree K[X] C := by
    refine Module.isTorsionFree_iff_algebraMap_injective.2
      ((RingHom.injective_iff_ker_eq_bot _).2 (of_not_not fun h ↦ hs0 ?_))
    have hm := ((RingHom.ker_isPrime (algebraMap K[X] C)).isMaximal h).eq_of_le
      (Ideal.IsPrime.ne_top inferInstance) (Ideal.comap_mono bot_le : _ ≤ p)
    rw [← hX]
    exact hm.ge hXp
  let := Localization.AtPrime.algebraOfLiesOver p P
  have : Algebra.IsUnramifiedAt K[X] P := by
    refine (Algebra.isUnramifiedAt_iff_map_eq K[X] p P).2 ⟨?_, le_antisymm ?_ ?_⟩
    · have h : Function.Surjective (algebraMap K P.ResidueField) := by
        let := Ideal.Quotient.field P
        have := finite_of_finite_type_of_isJacobsonRing K (C ⧸ P)
        rw [IsScalarTower.algebraMap_eq K (C ⧸ P)]
        exact P.bijective_algebraMap_quotient_residueField.2.comp
          IsAlgClosed.algebraMap_bijective_of_isIntegral.2
      refine ⟨fun x ↦ ?_⟩
      obtain ⟨c, rfl⟩ := h x
      rw [IsScalarTower.algebraMap_apply K p.ResidueField]
      exact isSeparable_algebraMap _
    · rw [← Localization.AtPrime.map_eq_maximalIdeal, IsScalarTower.algebraMap_eq K[X] C,
        ← Ideal.map_map]
      exact Ideal.map_mono Ideal.map_comap_le
    · rw [hmax, Ideal.span_singleton_le_iff_mem, ← hX, ← IsScalarTower.algebraMap_apply]
      exact Ideal.mem_map_of_mem _ hXp
  exact Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat P

/-- Dedekind domains of finite type over an algebraically closed field are smooth. -/
theorem smooth_of_isDedekindDomain (K C : Type*) [Field K] [IsAlgClosed K] [CommRing C]
    [IsDedekindDomain C] [Algebra K C] [Algebra.FiniteType K C] : Algebra.Smooth K C := by
  have : Algebra.FinitePresentation K C := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  refine ⟨Algebra.smoothLocus_eq_univ_iff.1 (Set.eq_univ_of_forall fun P ↦ ?_), inferInstance⟩
  by_cases hP : P.asIdeal = ⊥
  · have hM : P.asIdeal.primeCompl = nonZeroDivisors C := by
      ext x
      rw [Ideal.mem_primeCompl_iff, hP, Ideal.mem_bot, mem_nonZeroDivisors_iff_ne_zero]
    have : IsFractionRing C (Localization.AtPrime P.asIdeal) :=
      (hM ▸ inferInstance : IsLocalization (nonZeroDivisors C) (Localization.AtPrime P.asIdeal))
    let := IsFractionRing.toField C (K := Localization.AtPrime P.asIdeal)
    have : Algebra.EssFiniteType K (Localization.AtPrime P.asIdeal) := .comp K C _
    exact Algebra.FormallySmooth.of_perfectField (K := K) (L := Localization.AtPrime P.asIdeal)
  · obtain ⟨s, hs⟩ := exists_isEtaleAt_aeval K P.asIdeal hP
    let := (aeval (R := K) s).toRingHom.toAlgebra
    have : IsScalarTower K K[X] C := .of_algebraMap_eq fun c ↦ (aeval_C s c).symm
    have : Algebra.FormallyEtale K[X] (Localization.AtPrime P.asIdeal) := hs
    exact Algebra.FormallySmooth.comp K K[X] (Localization.AtPrime P.asIdeal)

/-- The integral closure of the affine line over an algebraically closed field in an étale algebra
over its function field is a smooth curve, finite over the line. -/
theorem smooth_integralClosure (K Q F : Type u) [Field K] [IsAlgClosed K] [Field Q] [Algebra K[X] Q]
    [IsFractionRing K[X] Q] [CommRing F] [Algebra K[X] F] [Algebra Q F] [IsScalarTower K[X] Q F]
    [Algebra.Etale Q F] [Algebra K F] [IsScalarTower K K[X] F] :
    Module.Finite K[X] (integralClosure K[X] F) ∧ Algebra.Smooth K (integralClosure K[X] F) := by
  obtain ⟨I, _, L, _, _, e, hL⟩ := (Algebra.Etale.iff_exists_algEquiv_prod Q F).1 inferInstance
  let (i : I) : Algebra K[X] (L i) := Algebra.compHom _ (algebraMap K[X] Q)
  have (i : I) : IsScalarTower K[X] Q (L i) := .of_algebraMap_eq' rfl
  let (i : I) : Algebra K (L i) := Algebra.compHom _ (algebraMap K K[X])
  have (i : I) : IsScalarTower K K[X] (L i) := .of_algebraMap_eq' rfl
  let D (i : I) := integralClosure K[X] (L i)
  have (i : I) : Module.Finite K[X] (D i) := by
    have := (hL i).1
    have := (hL i).2
    exact IsIntegralClosure.finite K[X] Q (L i) (D i)
  have (i : I) : IsDedekindDomain (D i) := by
    have := (hL i).1
    have := (hL i).2
    exact integralClosure.isDedekindDomain K[X] Q (L i)
  let f : (∀ i, D i) →ₐ[K[X]] F := (e.symm.toAlgHom.restrictScalars K[X]).comp
    (AlgHom.pi fun i ↦ (D i).val.comp (Pi.evalAlgHom K[X] _ i))
  have hf : Function.Injective f := e.symm.injective.comp fun x y h ↦
    funext fun i ↦ Subtype.ext (congrFun h i)
  have hr : f.range = integralClosure K[X] F := by
    ext x
    refine ⟨?_, fun hx ↦ ?_⟩
    · rintro ⟨y, rfl⟩
      exact (Algebra.IsIntegral.isIntegral y).map f
    · refine ⟨fun i ↦ ⟨e x i, ?_⟩, e.injective (by simp [f]; rfl)⟩
      exact hx.map ((Pi.evalAlgHom K[X] L i).comp (e.toAlgHom.restrictScalars K[X]))
  let g : (∀ i, D i) ≃ₐ[K[X]] integralClosure K[X] F :=
    (AlgEquiv.ofInjective f hf).trans (Subalgebra.equivOfEq _ _ hr)
  refine ⟨.of_surjective g.toLinearMap g.surjective, ?_⟩
  have (i : I) : Algebra.FiniteType K (D i) := .trans (S := K[X]) inferInstance inferInstance
  have (i : I) : Algebra.Smooth K (D i) := smooth_of_isDedekindDomain K (D i)
  have : Algebra.FiniteType K (∀ i, D i) := .trans (S := K[X]) inferInstance inferInstance
  have : Algebra.Smooth K (∀ i, D i) :=
    ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.1 inferInstance⟩
  exact .of_equiv (g.restrictScalars K)

end ComparisonTheorems.GeometricCanonicalBasis
