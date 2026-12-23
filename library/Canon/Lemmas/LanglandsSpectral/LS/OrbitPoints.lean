import Canon.Lemmas.InvariantTheory.Restriction.PolynomialFunctions
import Canon.Lemmas.LanglandsSpectral.LS.ParabolicOfOrbit
import Canon.Lemmas.RingTheory.OpenOrbit
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Spectrum.Prime.Jacobson

/-!
# Nilpotent linear forms with values in a field

Over an algebraically closed extension `K` a linear form on the Lie algebra at which the
invariants of positive degree vanish is conjugate by a `K`-point to one of finitely many forms
over `k`: the orbit maps of these jointly cover the nilpotent locus on closed points, hence, their
images being constructible, on all primes.

## Main results

* `LanglandsSpectral.mem_nilpotentCone_of_forall_lift_eq_zero`: linear forms over `k`.
* `LanglandsSpectral.exists_point_orbit`: linear forms over `K`.
-/

noncomputable section

open Coalgebra WithConv HopfAlgebra Module PrimeSpectrum

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] FDComod.lieActionLieRingModule FDComod.lieActionLieModule

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {M : FDComod k H}
  (hnd : (LieModule.traceForm k (PointDerivation k H) M).Nondegenerate)
  {X : Type u} [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y]
  {R : RootDatum ι X Y} (F : RootDecomposition φ R)

include hnd F in
/-- A vector whose form kills the invariants of positive degree is nilpotent. -/
theorem mem_nilpotentCone_of_forall_lift_eq_zero {v : PointDerivation k H}
    (hv : ∀ n : ℕ, 0 < n →
      ∀ f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n,
        (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) →
          SymmetricAlgebra.lift (LieModule.traceForm k (PointDerivation k H) M v) f = 0) :
    v ∈ nilpotentCone k H := by
  classical
  set B := LieModule.traceForm k (PointDerivation k H) M with hB
  refine (forall_invariant_eq_zero_iff_mem_nilpotentCone F.surjective F.isRootSpanned v).1
    fun d hd G hG hGinv => ?_
  let b := Module.finBasis k (PointDerivation k H)
  let y := LinearMap.BilinForm.dualBasis B hnd b
  obtain ⟨P, hP, rfl⟩ := b.exists_isHomogeneous_polynomialFunctionHom_eq hG
  let e := SymmetricAlgebra.equivMvPolynomial y
  have hw : ∀ w f, SymmetricAlgebra.lift (B w) f = b.polynomialFunctionHom (e f) w := by
    intro w f
    obtain ⟨Q, rfl⟩ := e.symm.surjective f
    rw [e.apply_symm_apply, Module.Basis.polynomialFunctionHom_apply,
      ← MvPolynomial.aeval_eq_eval]
    refine DFunLike.congr_fun (show (SymmetricAlgebra.lift (B w)).comp e.symm.toAlgHom =
      MvPolynomial.aeval (b.equivFun w) from MvPolynomial.algHom_ext fun i => ?_) Q
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X]
    change SymmetricAlgebra.lift (B w) (e.symm (MvPolynomial.X i)) = _
    rw [SymmetricAlgebra.equivMvPolynomial_symm_X, SymmetricAlgebra.lift_ι_apply]
    conv_lhs => rw [← b.sum_equivFun w]
    have hy : ∀ j, B (b j) (y i) = if j = i then 1 else 0 := fun j => by
      rw [hB, LieModule.traceForm_comm]
      exact LinearMap.BilinForm.apply_dualBasis_left hnd b i j
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, hy, smul_eq_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hval : ∀ w, SymmetricAlgebra.lift (B w) (e.symm P) = b.polynomialFunctionHom P w :=
    fun w => by
    rw [hw, e.apply_symm_apply]
  have hmem : e.symm P ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ d := by
    rw [← P.support_sum_monomial_coeff, map_sum]
    refine sum_mem fun m hm => ?_
    have hdeg : m.sum (fun _ n => n) = d := by
      simpa [Finsupp.weight_apply] using hP (MvPolynomial.mem_support_iff.1 hm)
    rw [← hdeg, MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes,
      ← Algebra.smul_def]
    refine Submodule.smul_mem _ _ ?_
    clear hdeg hm
    induction m using Finsupp.induction with
    | zero => simp [Submodule.mem_one]
    | single_add a n m ha hn ih =>
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun i l => (MvPolynomial.X i : MvPolynomial _ k) ^ l)
          (pow_zero _), map_mul, map_pow,
        SymmetricAlgebra.equivMvPolynomial_symm_X,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
        pow_add]
      exact Submodule.mul_mem_mul (Submodule.pow_mem_pow _ (LinearMap.mem_range_self _ _) n) ih
  have hinv : ∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g (e.symm P) = e.symm P := by
    intro g
    refine e.injective ((Module.Basis.polynomialFunctionHom_injective b) ?_)
    funext w
    rw [← hw, ← hw, hval]
    have hcomp : (SymmetricAlgebra.lift (B w)).comp (adjointOnPolynomials g) =
        SymmetricAlgebra.lift (B (lieAdjointRepresentation k H g⁻¹ w)) :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => by
        change SymmetricAlgebra.lift _ (SymmetricAlgebra.lift _ (SymmetricAlgebra.ι k _ ξ)) =
          SymmetricAlgebra.lift _ (SymmetricAlgebra.ι k _ ξ)
        simp only [SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
        conv_lhs => rw [← Representation.self_inv_apply (lieAdjointRepresentation k H) g w]
        exact traceForm_lieAdjointRepresentation M g _ ξ)
    rw [← AlgHom.comp_apply, hcomp, hval, hGinv.2]
  exact (hval v).symm.trans (hv d hd _ hmem hinv)

include hnd F in
/-- **Nilpotent forms over a field are conjugate to forms over `k`.** -/
theorem exists_point_orbit {E : Set (PointDerivation k H)} (hE : E.Finite)
    (hcover : ∀ y ∈ nilpotentCone k H, ∃ e ∈ E, ∃ g, lieAdjointRepresentation k H g e = y)
    {K : Type w} [Field K] [IsAlgClosed K] [Algebra k K] (χ : PointDerivation k H →ₗ[k] K)
    (hχ : ∀ n : ℕ, 0 < n →
      ∀ f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n,
        (∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f) →
          SymmetricAlgebra.lift χ f = 0) :
    ∃ e ∈ E, ∃ g : H →ₐ[k] K, ∀ η,
      g (orbitFunction k H (LieModule.traceForm k (PointDerivation k H) M e) η) = χ η := by
  classical
  set B := LieModule.traceForm k (PointDerivation k H) M
  let A := SymmetricAlgebra k (PointDerivation k H)
  have : Algebra.FiniteType k A := Algebra.FiniteType.equiv inferInstance
    (SymmetricAlgebra.equivMvPolynomial (Module.finBasis k (PointDerivation k H))).symm
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  let o : PointDerivation k H → A →ₐ[k] H := fun e =>
    SymmetricAlgebra.lift (orbitFunction k H (B e))
  let Inv : Set A := {f | ∃ n : ℕ, 0 < n ∧
    f ∈ LinearMap.range (SymmetricAlgebra.ι k (PointDerivation k H)) ^ n ∧
      ∀ g : WithConv (H →ₐ[k] k), adjointOnPolynomials g f = f}
  let p : PrimeSpectrum A :=
    ⟨RingHom.ker (SymmetricAlgebra.lift χ), RingHom.ker_isPrime _⟩
  have hpI : p ∈ zeroLocus Inv := (mem_zeroLocus _ _).2 fun f ⟨n, hn, hf, hinv⟩ =>
    RingHom.mem_ker.2 (hχ n hn f hf hinv)
  have hfp : ∀ e, (o e : A →+* H).FinitePresentation := fun e => by
    let _ : Algebra A H := (o e : A →+* H).toAlgebra
    have : IsScalarTower k A H :=
      IsScalarTower.of_algebraMap_eq fun c => ((o e).commutes c).symm
    have : Algebra.FiniteType A H := Algebra.FiniteType.of_restrictScalars_finiteType k A H
    exact Algebra.FinitePresentation.of_finiteType.mp this
  let U : Set (PrimeSpectrum A) := ⋃ e ∈ E, Set.range (comap (o e : A →+* H))
  have hU : Topology.IsConstructible U :=
    Topology.IsConstructible.biUnion hE fun e _ => isConstructible_range_comap (hfp e)
  obtain ⟨e, he, q, hq⟩ : ∃ e ∈ E, ∃ q : PrimeSpectrum H, comap (o e : A →+* H) q = p := by
    by_contra hcon
    have hp : p ∈ Uᶜ := fun h => by
      simp only [U, Set.mem_iUnion, exists_prop] at h
      obtain ⟨e, he, q, hq⟩ := h
      exact hcon ⟨e, he, q, hq⟩
    obtain ⟨S, hS⟩ := exists_constructibleSetData_iff.2 hU.compl
    rw [← hS] at hp
    simp only [ConstructibleSetData.toSet, Set.mem_iUnion, exists_prop] at hp
    obtain ⟨C, hC, hpC⟩ := hp
    have hloc : IsLocallyClosed (C.toSet ∩ zeroLocus Inv) :=
      (((isClosed_zeroLocus _).isLocallyClosed).inter
        (isClosed_zeroLocus _).isOpen_compl.isLocallyClosed).inter
          (isClosed_zeroLocus _).isLocallyClosed
    obtain ⟨q, ⟨hqC, hqI⟩, hq⟩ := nonempty_inter_closedPoints (Z := C.toSet ∩ zeroLocus Inv)
      ⟨p, hpC, hpI⟩ hloc
    have : q.asIdeal.IsMaximal := (isClosed_singleton_iff_isMaximal q).1 hq
    obtain ⟨χ₀, hχ₀⟩ := OpenOrbit.exists_ker_eq (k := k) q.asIdeal
    obtain ⟨v, hv⟩ : ∃ v, B v = χ₀.toLinearMap ∘ₗ SymmetricAlgebra.ι k _ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).1 ((injective_iff_map_eq_zero B).2 fun ξ hξ =>
          hnd.1 ξ fun η => LinearMap.congr_fun hξ η) _
    have hlift : SymmetricAlgebra.lift (B v) = χ₀ :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => by simp [hv])
    obtain ⟨e, he, g, hg⟩ := hcover v (mem_nilpotentCone_of_forall_lift_eq_zero hnd F
      fun n hn f hf hinv => by
        rw [hlift, ← RingHom.mem_ker, hχ₀]
        exact (mem_zeroLocus _ _).1 hqI ⟨n, hn, hf, hinv⟩)
    have hqU : q ∈ U := by
      refine Set.mem_iUnion₂.2 ⟨e, he, ⟨RingHom.ker ((g⁻¹).ofConv), RingHom.ker_isPrime _⟩,
        PrimeSpectrum.ext ?_⟩
      have hcomp : ((g⁻¹).ofConv).comp (o e) = χ₀ := hlift ▸
        SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ => by
          change ((g⁻¹).ofConv.comp (SymmetricAlgebra.lift (orbitFunction k H (B e))))
            (SymmetricAlgebra.ι k _ ξ) = SymmetricAlgebra.lift (B v) (SymmetricAlgebra.ι k _ ξ)
          rw [AlgHom.comp_apply, SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply,
            point_orbitFunction, ← hg]
          exact (traceForm_lieAdjointRepresentation M g e _).symm.trans
            (congrArg _ (Representation.self_inv_apply _ g ξ)))
      rw [← hχ₀, ← hcomp]
      rfl
    have hqS : q ∈ Uᶜ := hS ▸ Set.mem_biUnion hC hqC
    exact hqS hqU
  -- a point over `K` of the fibre
  let _ : Algebra A H := (o e : A →+* H).toAlgebra
  let _ : Algebra A K := (SymmetricAlgebra.lift χ).toRingHom.toAlgebra
  have : IsScalarTower k A H := IsScalarTower.of_algebraMap_eq fun c => ((o e).commutes c).symm
  have : IsScalarTower k A K :=
    IsScalarTower.of_algebraMap_eq fun c => ((SymmetricAlgebra.lift χ).commutes c).symm
  have : Algebra.FiniteType A H := Algebra.FiniteType.of_restrictScalars_finiteType k A H
  have : p.asIdeal.IsPrime := p.isPrime
  let κ := p.asIdeal.ResidueField
  have : Nontrivial (TensorProduct A κ H) := p.nontrivial_iff_mem_rangeComap.2 ⟨q, hq⟩
  let _ : Algebra κ K :=
    (Ideal.ResidueField.liftₐ p.asIdeal (Algebra.ofId A K) le_rfl
      fun _ ha => IsUnit.mk0 _ ha).toRingHom.toAlgebra
  have : IsScalarTower A κ K := IsScalarTower.of_algebraMap_eq fun a =>
    ((Ideal.ResidueField.liftₐ p.asIdeal (Algebra.ofId A K) le_rfl fun _ ha =>
      IsUnit.mk0 _ ha).commutes a).symm
  have : Nontrivial (TensorProduct κ K (TensorProduct A κ H)) :=
    ((Module.Free.chooseBasis κ K).tensorProduct
      (Module.Free.chooseBasis κ (TensorProduct A κ H))).repr.toEquiv.nontrivial
  have : Nontrivial (TensorProduct A K H) := RingHom.domain_nontrivial
    (Algebra.TensorProduct.lift
      ((Algebra.TensorProduct.includeLeft :
          K →ₐ[κ] TensorProduct κ K (TensorProduct A κ H)).restrictScalars A)
      (((Algebra.TensorProduct.includeRight :
          TensorProduct A κ H →ₐ[κ] TensorProduct κ K (TensorProduct A κ H)).restrictScalars A).comp
        (Algebra.TensorProduct.includeRight : H →ₐ[A] TensorProduct A κ H))
      fun _ _ => Commute.all _ _).toRingHom
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (TensorProduct A K H)
  obtain ⟨ψ, -⟩ := OpenOrbit.exists_ker_eq (k := K) m
  refine ⟨e, he, (ψ.restrictScalars k).comp
    ((Algebra.TensorProduct.includeRight : H →ₐ[A] TensorProduct A K H).restrictScalars k),
    fun η => ?_⟩
  change ψ (1 ⊗ₜ[A] orbitFunction k H (B e) η) = χ η
  have h1 : algebraMap A H (SymmetricAlgebra.ι k _ η) = orbitFunction k H (B e) η :=
    SymmetricAlgebra.lift_ι_apply _ _
  have h2 : algebraMap A K (SymmetricAlgebra.ι k _ η) = χ η :=
    SymmetricAlgebra.lift_ι_apply _ _
  rw [← h1, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul,
    ← Algebra.algebraMap_eq_smul_one, h2]
  exact ψ.commutes (χ η)

end LanglandsSpectral
