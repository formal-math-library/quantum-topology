/-
Smooth base change for strict localisations of an affine line over a strictly local ring.
-/
import Canon.Lemmas.GeometricCanonicalBasis.IntegralMorphism.EtaleSections
import Canon.Lemmas.GeometricCanonicalBasis.IntegralMorphism.Idempotents
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.EtaleSections
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.ConstantClass
import Canon.Lemmas.GeometricCanonicalBasis.SmoothBaseChange.LineFibre
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.NormalDomain
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Connected

/-!
# Smooth base change in one variable

Let `A` be a strictly local ring and `B` a strict localisation of the affine line over `A` at a
point over the closed point. Then `C` and `C ⊗ B` have the same cohomology of roots of unity, for
every algebra `C` over `A`.

It is enough to consider an integrally closed domain `C` with algebraically closed field of
fractions `K`, and then `K` itself. So one has to show that `K ⊗ B` has no cohomology in positive
degrees. In degree one, rigidity allows one to replace `K` by the algebraic closure of the image of
`A`. This is the field of fractions of an integral extension `W` of this image, and `W ⊗ B` is again
strictly local.

## Main results

* `isTorsionAcyclic_tensorProduct`: `K ⊗ B` is acyclic.
* `isTorsionEquiv_includeLeft`: smooth base change.
-/

universe u v

open Polynomial TensorProduct nonZeroDivisors StatementNotions StatementNotions.EtaleCohomology
open Algebra.TensorProduct (includeLeft)

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] Polynomial.algebra

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0) {A B : Type u} [CommRing A] [IsLocalRing A] [HasEtaleSections A] [Algebra k A]
  [CommRing B] [Algebra A B] [Algebra A[X] B] [IsScalarTower A A[X] B]
  (hB : IsStrictLocalization A[X] B) [IsLocalHom (algebraMap A B)]

include hN hB

/-- The fibres of `B` over the geometric points of `A` are connected and acyclic. -/
theorem isTorsionAcyclic_tensorProduct (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra A K] [IsScalarTower k A K] :
    IsDomain (K ⊗[A] B) ∧ J.IsTorsionAcyclic N (K ⊗[A] B) := by
  have := hB.isLocalRing
  have := hB.hasEtaleSections
  let A' := A ⧸ RingHom.ker (algebraMap A K)
  let : Algebra A' K := (RingHom.kerLift (algebraMap A K)).toAlgebra
  have : IsScalarTower A A' K := .of_algebraMap_eq fun _ => rfl
  have : FaithfulSMul A' K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (RingHom.kerLift_injective _)
  have : IsDomain A' := (FaithfulSMul.algebraMap_injective A' K).isDomain _
  obtain ⟨W, K', _, _, _, _, _, _, _, _, _, _⟩ := exists_isIntegrallyClosed_isAlgClosed A'
  -- structures of algebra
  let : Algebra A' K' := ((algebraMap W K').comp (algebraMap A' W)).toAlgebra
  have : IsScalarTower A' W K' := .of_algebraMap_eq' rfl
  have : FaithfulSMul A' K' := .trans A' W K'
  have : Algebra.IsAlgebraic W K' := IsLocalization.isAlgebraic K' W⁰
  have : Algebra.IsAlgebraic A' K' := .trans A' W K'
  let f : K' →ₐ[A'] K := IsAlgClosed.lift
  let : Algebra K' K := f.toRingHom.toAlgebra
  let : Algebra A W := ((algebraMap A' W).comp (algebraMap A A')).toAlgebra
  have : IsScalarTower A A' W := .of_algebraMap_eq' rfl
  let : Algebra k W := ((algebraMap A W).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A W := .of_algebraMap_eq' rfl
  let : Algebra A K' := ((algebraMap W K').comp (algebraMap A W)).toAlgebra
  have : IsScalarTower A W K' := .of_algebraMap_eq' rfl
  let : Algebra k K' := ((algebraMap A K').comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A K' := .of_algebraMap_eq' rfl
  have : IsScalarTower k W K' := .of_algebraMap_eq' rfl
  have : IsScalarTower A K' K := .of_algebraMap_eq fun a => (f.commutes (algebraMap A A' a)).symm
  have : IsScalarTower k K' K := .to₁₃₄ k A K' K
  have : Algebra.IsIntegral A W := .trans A'
  have := HasEtaleSections.isLocalRing_of_isDomain A W
  have := isLocalRing_tensorProduct_of_isIntegral A B W
  have := hasEtaleSections_of_isIntegral B (B ⊗[A] W)
  have hWB : IsLocalRing (W ⊗[A] B) := (Algebra.TensorProduct.comm A B W).toRingEquiv.isLocalRing
  have := hasEtaleSections_of_surjective (W ⊗[A] B)
    (f := (Algebra.TensorProduct.comm A B W).toRingEquiv.toRingHom) (AlgEquiv.surjective _)
  have hNK' : (N : K') ≠ 0 := by
    rw [← map_natCast (algebraMap k K')]
    exact (_root_.map_ne_zero _).2 hN
  have hN0 : N ≠ 0 := fun h => hN (by rw [h, Nat.cast_zero])
  have hW : J.IsTorsionAcyclic N (W ⊗[A] B) :=
    J.isTorsionAcyclic_of_hasEtaleSections hN0
      (by simpa using (IsUnit.mk0 _ hN).map (algebraMap k (W ⊗[A] B)))
  have hK' : J.IsTorsionAcyclic N (K' ⊗[A] B) := fun n x hNx hx =>
    (isTorsionEquiv_map_fractionRing J hN W K' hB.ind_etaleAlgebras).isTorsionBoundary (hW n) hNx hx
  refine ⟨?_, fun n x hNx hx => ?_⟩
  · have hK'B : IsDomain (K' ⊗[A] B) := by
      obtain ⟨_, _, hC⟩ := exists_algebra_polynomial W hB.ind_etaleAlgebras
      have hC' : IsStrictLocalization W[X] (W ⊗[A] B) :=
        ⟨hWB, inferInstance, hC⟩
      have := hC'.isDomain
      have hW : Function.Injective (algebraMap W (W ⊗[A] B)) := by
        rw [IsScalarTower.algebraMap_eq W W[X]]
        exact hC'.algebraMap_injective.comp C_injective
      have hM : Algebra.algebraMapSubmonoid (W ⊗[A] B) W⁰ ≤ (W ⊗[A] B)⁰ := by
        rintro _ ⟨w, hw, rfl⟩
        exact mem_nonZeroDivisors_of_ne_zero
          ((map_ne_zero_iff _ hW).2 (nonZeroDivisors.ne_zero hw))
      have : IsDomain ((W ⊗[A] B) ⊗[W] K') := IsLocalization.isDomain_of_le_nonZeroDivisors _ hM
      exact ((Algebra.TensorProduct.cancelBaseChange A W W K' B).symm.trans
        (Algebra.TensorProduct.comm W K' (W ⊗[A] B))).toMulEquiv.isDomain _
    have := isDomain_tensorProduct K' K (K' ⊗[A] B)
    exact (Algebra.TensorProduct.cancelBaseChange A K' K K B).symm.toMulEquiv.isDomain _
  cases n with
  | zero =>
    let e := (Algebra.TensorProduct.cancelBaseChange A K' K K B).restrictScalars k
    exact ((FlasqueComplex.isTorsionSurjective_of_comp_eq_id e.comp_symm).comp
      (J.isTorsionSurjective_restrictScalars (isTorsionSurjective_includeRight
        (J.restrictScalars K') hNK' K (K' ⊗[A] B)))).isTorsionBoundary (hK' 0) hNx hx
  | succ n =>
    let e := (Algebra.IsPushout.cancelBaseChangeAlg A K A[X] K[X] B).restrictScalars k
    exact (FlasqueComplex.isTorsionEquiv_algEquiv e).isTorsionBoundary
      (fun y => J.isTorsionBoundary_of_ind (by
        rw [← map_natCast (algebraMap k K)]
        exact (_root_.map_ne_zero _).2 hN) hB.ind_etaleAlgebras) hNx hx

/-- Smooth base change for the cohomology of algebraically closed fields. -/
theorem isTorsionEquiv_includeLeft_field (K : Type u) [Field K] [IsAlgClosed K] [Algebra k K]
    [Algebra A K] [IsScalarTower k A K] :
    J.IsTorsionEquiv N (includeLeft : K →ₐ[k] K ⊗[A] B) := by
  have hN0 : N ≠ 0 := fun h => hN (by rw [h, Nat.cast_zero])
  obtain ⟨_, hK⟩ := isTorsionAcyclic_tensorProduct J hN hB K
  refine J.isTorsionEquiv_of_isTorsionAcyclic hN0 (J.isTorsionAcyclic_of_hasEtaleSections hN0
    (by simpa using (IsUnit.mk0 _ hN).map (algebraMap k K))) hK
    (fun x _ h => (algebraMap K (K ⊗[A] B)).injective (h.trans (map_one _).symm)) fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := IsIntegrallyClosed.exists_isRoot_algebraMap_eq K K (x := y)
    (monic_X_pow_sub_C 1 hN0) (by simp [hy])
  exact ⟨x, by simpa [sub_eq_zero] using hx, rfl⟩

/-- Smooth base change for the cohomology of absolutely integrally closed domains. -/
theorem isTorsionEquiv_includeLeft_of_isAlgClosed (V : Type u) [CommRing V] [IsDomain V]
    [IsIntegrallyClosed V] [IsAlgClosed (FractionRing V)] [Algebra k V] [Algebra A V]
    [IsScalarTower k A V] : J.IsTorsionEquiv N (includeLeft : V →ₐ[k] V ⊗[A] B) := by
  let K := FractionRing V
  refine (isTorsionEquiv_map_fractionRing J hN V K hB.ind_etaleAlgebras).of_comp_left ?_
  convert (isTorsionEquiv_includeLeft_field J hN hB K).comp (isTorsionEquiv_fractionRing J hN V K)
    using 1
  exact AlgHom.ext fun v => Algebra.TensorProduct.map_tmul ..

/-- **Smooth base change**: the cohomology of an algebra over a strictly local ring does not change
under base change to strict localisations of the line over this ring. -/
theorem isTorsionEquiv_includeLeft (C : Type u) [CommRing C] [Algebra k C] [Algebra A C]
    [IsScalarTower k A C] : J.IsTorsionEquiv N (includeLeft : C →ₐ[k] C ⊗[A] B) := by
  refine J.isTorsionEquiv_of_forall_isAlgClosed (fun h => hN (by rw [h, Nat.cast_zero]))
    (includeLeft : C →ₐ[C] C ⊗[A] B) (by simpa using (IsUnit.mk0 _ hN).map (algebraMap k C))
    fun V _ _ _ _ _ _ _ _ => ?_
  let : Algebra A V := ((algebraMap C V).comp (algebraMap A C)).toAlgebra
  have : IsScalarTower A C V := .of_algebraMap_eq' rfl
  have : IsScalarTower k A V := .to₁₂₄ k A C V
  refine (isTorsionEquiv_includeLeft_of_isAlgClosed J hN hB V).of_algEquiv
    ((Algebra.TensorProduct.rid C V V).symm.restrictScalars k)
    ((Algebra.TensorProduct.cancelBaseChange A C V V B).symm.restrictScalars k) ?_
  exact AlgHom.ext fun v => by simp

end ComparisonTheorems.GeometricCanonicalBasis
