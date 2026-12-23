/-
Polynomial maps with an invertible Jacobian matrix and divisibility.
-/
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Smooth.Flat

/-!
# The Jacobian criterion and divisibility

A polynomial map of an affine space to one of the same dimension is étale, and so flat, where its
Jacobian determinant is invertible.  So if a polynomial vanishes at all values of the map that are
zeros of a prime `p`, and one of these values has an invertible Jacobian determinant, then `p`
divides it.

## Main results

* `FurtherTheory.formallyEtale_of_isUnit_det`: the Jacobian criterion.
* `FurtherTheory.dvd_of_forall_eval_eq_zero`: divisibility.
-/

noncomputable section

open MvPolynomial TensorProduct

namespace FurtherTheory

/-- **The Jacobian criterion.** -/
theorem formallyEtale_of_isUnit_det {k T ι κ : Type*} [CommRing k] [CommRing T] [Algebra k T]
    [Fintype ι] [DecidableEq ι] [Algebra (MvPolynomial ι k) T] [Algebra (MvPolynomial κ k) T]
    [IsScalarTower k (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial κ k) T]
    [Algebra.FormallyEtale (MvPolynomial κ k) T] (e : ι ≃ κ) {Φ : ι → MvPolynomial κ k}
    (hΦ : ∀ i, algebraMap (MvPolynomial ι k) T (X i) = algebraMap (MvPolynomial κ k) T (Φ i))
    (hdet : IsUnit (Matrix.of fun j i ↦
      algebraMap (MvPolynomial κ k) T (pderiv (e j) (Φ i))).det) :
    Algebra.FormallyEtale (MvPolynomial ι k) T := by
  let v : Module.Basis ι T (T ⊗[MvPolynomial ι k] Ω[MvPolynomial ι k⁄k]) :=
    (KaehlerDifferential.mvPolynomialBasis k ι).baseChange T
  let w : Module.Basis ι T Ω[T⁄k] :=
    (((KaehlerDifferential.mvPolynomialBasis k κ).baseChange T).map
      (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial κ k) T)).reindex e.symm
  have hvw : LinearMap.toMatrix v w (KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) T) =
      Matrix.of fun j i ↦ algebraMap (MvPolynomial κ k) T (pderiv (e j) (Φ i)) := by
    ext j i
    have h1 : KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) T (v i) =
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k (MvPolynomial κ k) T
          (1 ⊗ₜ KaehlerDifferential.D k _ (Φ i)) := by
      rw [Module.Basis.baseChange_apply, KaehlerDifferential.mapBaseChange_tmul,
        KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
        KaehlerDifferential.mapBaseChange_tmul, KaehlerDifferential.mvPolynomialBasis_apply,
        KaehlerDifferential.map_D, KaehlerDifferential.map_D, hΦ]
    rw [LinearMap.toMatrix_apply, h1, Module.Basis.repr_reindex_apply, Equiv.symm_symm,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      Module.Basis.baseChange_repr_tmul, KaehlerDifferential.mvPolynomialBasis_repr_apply,
      Algebra.smul_def, mul_one, Matrix.of_apply]
  have hbij : Function.Bijective (KaehlerDifferential.mapBaseChange k (MvPolynomial ι k) T) := by
    rw [← hvw] at hdet
    have h := (LinearEquiv.ofIsUnitDet hdet).bijective
    rwa [← LinearEquiv.coe_coe, LinearEquiv.coe_ofIsUnitDet] at h
  have : Algebra.FormallySmooth k T := Algebra.FormallySmooth.comp k (MvPolynomial κ k) T
  refine ⟨?_, ?_⟩
  · refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    obtain ⟨y, rfl⟩ := KaehlerDifferential.map_surjective k (MvPolynomial ι k) T x
    exact (KaehlerDifferential.exact_mapBaseChange_map k (MvPolynomial ι k) T y).2 (hbij.2 y)
  · refine subsingleton_of_forall_eq 0 fun x ↦ ?_
    have h1 : Algebra.H1Cotangent.δ k (MvPolynomial ι k) T x = 0 := hbij.1 (by
      rw [map_zero]
      exact (Algebra.H1Cotangent.exact_δ_mapBaseChange k (MvPolynomial ι k) T _).2 ⟨x, rfl⟩)
    obtain ⟨y, rfl⟩ := (Algebra.H1Cotangent.exact_map_δ k (MvPolynomial ι k) T x).1 h1
    rw [Subsingleton.elim y 0, map_zero]

/-- **Divisibility.**  If a polynomial vanishes at the values of a polynomial map that are zeros of
a prime, and one of these values has an invertible Jacobian matrix, the prime divides it. -/
theorem dvd_of_forall_eval_eq_zero {k ι κ : Type*} [Field k] [IsAlgClosed k] [Fintype ι]
    [DecidableEq ι] [Finite κ] (e : ι ≃ κ) {Φ : ι → MvPolynomial κ k} {z₀ : κ → k}
    (hdet : (Matrix.of fun j i ↦ eval z₀ (pderiv (e j) (Φ i))).det ≠ 0) {p a : MvPolynomial ι k}
    (hp : Prime p) (h₀ : eval (fun i ↦ eval z₀ (Φ i)) p = 0)
    (h : ∀ z, eval (fun i ↦ eval z (Φ i)) p = 0 → eval (fun i ↦ eval z (Φ i)) a = 0) : p ∣ a := by
  have hcomp : ∀ z b, eval z (aeval Φ b) = eval (fun i ↦ eval z (Φ i)) b := fun z b ↦ by
    have h1 : (aeval (R := k) z).comp (aeval Φ) = aeval fun i ↦ eval z (Φ i) :=
      algHom_ext fun i ↦ by simp [aeval_eq_eval]
    exact AlgHom.congr_fun h1 b
  let J : MvPolynomial κ k := (Matrix.of fun j i ↦ pderiv (e j) (Φ i)).det
  have hJ : eval z₀ J ≠ 0 := by
    rw [RingHom.map_det]
    exact hdet
  let : Algebra (MvPolynomial ι k) (MvPolynomial κ k) := (aeval (R := k) Φ).toRingHom.toAlgebra
  have : IsScalarTower k (MvPolynomial ι k) (MvPolynomial κ k) :=
    IsScalarTower.of_algebraMap_eq' (aeval (R := k) Φ).comp_algebraMap.symm
  let T := Localization.Away J
  have : IsScalarTower k (MvPolynomial ι k) T := IsScalarTower.of_algebraMap_eq' (by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial ι k) (MvPolynomial κ k) T, RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq k (MvPolynomial ι k) (MvPolynomial κ k),
      ← IsScalarTower.algebraMap_eq])
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := T) (Submonoid.powers J)
  have : Algebra.FormallyEtale (MvPolynomial ι k) T := by
    refine formallyEtale_of_isUnit_det e (Φ := Φ) (fun i ↦ ?_) ?_
    · rw [IsScalarTower.algebraMap_apply (MvPolynomial ι k) (MvPolynomial κ k) T]
      exact congrArg _ (aeval_X Φ i)
    · convert IsLocalization.Away.algebraMap_isUnit (S := T) J
      rw [RingHom.map_det]
      rfl
  have : Algebra.FinitePresentation (MvPolynomial κ k) T :=
    IsLocalization.Away.finitePresentation J
  have : Algebra.FinitePresentation k T := .trans k (MvPolynomial κ k) T
  have : Algebra.FinitePresentation (MvPolynomial ι k) T :=
    .of_restrict_scalars_finitePresentation k _ _
  have : Algebra.Smooth (MvPolynomial ι k) T := ⟨inferInstance, inferInstance⟩
  -- the prime ideal of the point, and a smaller one over the given prime
  let ψ : T →+* k := IsLocalization.Away.lift J (g := eval z₀) (isUnit_iff_ne_zero.2 hJ)
  have hψ : ∀ b, ψ (algebraMap (MvPolynomial ι k) T b) =
      eval (fun i ↦ eval z₀ (Φ i)) b := fun b ↦ by
    rw [IsScalarTower.algebraMap_apply (MvPolynomial ι k) (MvPolynomial κ k) T]
    exact (IsLocalization.Away.lift_eq J _ _).trans (hcomp z₀ b)
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have := RingHom.ker_isPrime ψ
  obtain ⟨P, -, hP, hPp⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {p})
    (q := (RingHom.ker ψ).under (MvPolynomial ι k)) (RingHom.ker ψ) (by
      rw [Ideal.span_singleton_le_iff_mem]
      exact (hψ p).trans h₀)
  -- the Nullstellensatz
  have hrad : aeval Φ a ∈ (Ideal.span {aeval Φ p}).radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := k), mem_vanishingIdeal_iff]
    intro z hz
    have hz' := mem_zeroLocus_iff.1 hz _ (Ideal.mem_span_singleton_self _)
    rw [aeval_eq_eval, hcomp] at hz' ⊢
    exact h z hz'
  obtain ⟨n, hn⟩ := hrad
  have hmem : ∀ b : MvPolynomial ι k, b ∈ Ideal.span {p} ↔
      algebraMap (MvPolynomial κ k) T (aeval Φ b) ∈ P := fun b ↦ by
    rw [hPp.over, Ideal.mem_comap,
      IsScalarTower.algebraMap_apply (MvPolynomial ι k) (MvPolynomial κ k) T]
    rfl
  rw [← Ideal.mem_span_singleton, hmem]
  refine hP.mem_of_pow_mem n ?_
  rw [← map_pow]
  exact (Ideal.span_singleton_le_iff_mem (P.comap (algebraMap (MvPolynomial κ k) T))).2
    ((hmem p).1 (Ideal.mem_span_singleton_self p)) hn

end FurtherTheory
