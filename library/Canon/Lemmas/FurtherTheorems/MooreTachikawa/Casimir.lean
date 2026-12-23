/-
Casimir functions on symplectic correspondences.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.InvariantTheory.Comodule.Infinitesimal
import Canon.Lemmas.InvariantTheory.Comodule.Points
import Canon.FurtherTheorems.MooreTachikawa.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Casimir functions and moment maps

A function whose Hamiltonian derivation is zero is constant along the symplectic leaves, so all
derivations kill it.  On a symplectic correspondence the derivation that generates the scaling
multiplies a function by its weight, so a Casimir function of non-zero weight vanishes.  A moment
map is therefore determined by the action that it generates and by its weight.

## Main definitions

* `FurtherTheorems.MooreTachikawa.Scaling.euler`: the derivation that generates a scaling.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.eq_zero_of_bracket_eq_zero`: Casimir functions.
* `FurtherTheorems.MooreTachikawa.Correspondence.comoment_eq`: uniqueness of moment maps.
-/

noncomputable section

open HopfAlgebra TensorProduct WithConv
open LaurentPolynomial (C T)

namespace FurtherTheorems.MooreTachikawa

open GarsideBaxter.MooreTachikawa

section Holonomic

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- A derivation of a reduced ring preserves its minimal primes. -/
theorem derivation_mem_of_mem_minimalPrimes [IsReduced A] (D : Derivation ℂ A A) {p : Ideal A}
    (hp : p ∈ minimalPrimes A) {a : A} (ha : a ∈ p) : D a ∈ p := by
  have hprime : p.IsPrime := hp.isPrime
  obtain ⟨s, hs, hsa⟩ : ∃ s ∉ p, s * a = 0 := by
    have h : algebraMap A (Localization.AtPrime p) a ∈ nilradical (Localization.AtPrime p) := by
      have h := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes
        (A := Localization.AtPrime p) p ⊥ hp
      rw [Ideal.map_bot] at h
      exact h.ge (Ideal.mem_map_of_mem _ ha)
    rw [nilradical_eq_zero, Ideal.zero_eq_bot, Ideal.mem_bot,
      IsLocalization.map_eq_zero_iff p.primeCompl] at h
    exact ⟨h.choose, h.choose.2, h.choose_spec⟩
  have h : s * D a + a * D s = 0 := by
    rw [← smul_eq_mul, ← smul_eq_mul, ← D.leibniz, hsa, map_zero]
  refine (hprime.mem_or_mem ?_).resolve_left hs
  rw [eq_neg_of_add_eq_zero_left h]
  exact neg_mem (p.mul_mem_right _ ha)

/-- On a reduced holonomic algebra every derivation kills the Casimir functions. -/
theorem derivation_eq_zero_of_bracket_eq_zero [IsReduced A] {P : PoissonAlgebra ℂ A}
    (hP : IsHolonomic P) {c : A} (hc : ∀ a, P.bracket a c = 0) (D : Derivation ℂ A A) :
    D c = 0 := by
  suffices h : D c ∈ sInf (minimalPrimes A) by
    rwa [minimalPrimes, Ideal.sInf_minimalPrimes, ← Ideal.zero_eq_bot,
      ← nilradical, nilradical_eq_zero] at h
  refine Submodule.mem_sInf.mpr fun (p : Ideal A) hp ↦ ?_
  have : p.IsPrime := hp.isPrime
  let K := AlgebraicClosure (FractionRing (A ⧸ p))
  let φ : A →ₐ[ℂ] K := (IsScalarTower.toAlgHom ℂ (A ⧸ p) K).comp (Ideal.Quotient.mkₐ ℂ p)
  have hφ : ∀ a, φ a = 0 ↔ a ∈ p := fun a ↦ by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff (algebraMap (A ⧸ p) K)
      ((algebraMap (FractionRing (A ⧸ p)) K).injective.comp
        (IsFractionRing.injective (A ⧸ p) (FractionRing (A ⧸ p))))
  have h := hP.sum_mul_eq_zero (ι := Unit) (φ := φ) (δ := φ.toLinearMap ∘ₗ D.toLinearMap)
    (c := fun _ ↦ 1) (x := fun _ ↦ c)
    (fun a b ↦ by simp [mul_comm])
    (fun a ha ↦ (hφ _).mpr (derivation_mem_of_mem_minimalPrimes D hp ((hφ a).mp ha)))
    fun a ↦ by simp [hc]
  exact (hφ _).mp (by simpa using h)

end Holonomic

/-- The derivative at one of a Laurent polynomial. -/
def derivativeAtOne : LaurentPolynomial ℂ →ₗ[ℂ] ℂ :=
  Finsupp.linearCombination ℂ (fun n : ℤ ↦ (n : ℂ)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- The derivative of a monomial. -/
@[simp]
theorem derivativeAtOne_C_mul_T (a : ℂ) (n : ℤ) : derivativeAtOne (C a * T n) = a * n := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  exact Finsupp.linearCombination_single ℂ a n

/-- The derivative at one is a point derivation. -/
theorem isPointDerivation_derivativeAtOne :
    RightComodule.IsPointDerivation derivativeAtOne := fun f g ↦ by
  induction f using LaurentPolynomial.induction_on' with
  | add f f' hf hf' => simp only [add_mul, map_add, hf, hf']; ring
  | C_mul_T n a =>
    induction g using LaurentPolynomial.induction_on' with
    | add g g' hg hg' => simp only [mul_add, map_add, hg, hg']; ring
    | C_mul_T m b =>
      rw [show C a * T n * (C b * T m) = C (a * b) * T (n + m) by
        rw [map_mul, LaurentPolynomial.T_add]; ring]
      simp only [derivativeAtOne_C_mul_T, LaurentPolynomial.counit_C_mul_T,
        CommSemiring.counit_apply, Int.cast_add]
      ring

namespace Scaling

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}

/-- The points of `ℂ^×` act as a group. -/
theorem act_act (s : Scaling P) (t u : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) (x : A) :
    s.act t (s.act u x) = s.act (toConv t * toConv u).ofConv x := by
  have h : ∀ t x, s.act t x = s.coaction.reynolds t.toLinearMap x := s.act_apply
  simp only [h, RightComodule.reynolds_apply]
  rw [← RightComodule.rid_lTensor_rTensor s.coaction.coact u.toLinearMap,
    RightComodule.rid_lTensor_tensor (k := ℂ), s.coaction.assoc_rTensor_coact,
    ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
  refine congrArg (TensorProduct.rid ℂ A)
    (LinearMap.congr_fun (congrArg (LinearMap.lTensor A) (LinearMap.ext fun f ↦ ?_)) _)
  rw [AlgHom.toLinearMap_apply, AlgHom.convMul_apply]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [mul_comm]

/-- The points of `ℂ^×` act by automorphisms. -/
theorem surjective_act (s : Scaling P) (t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ) :
    Function.Surjective (s.act t) := fun x ↦ ⟨s.act (pointInv t) x, by
  rw [act_act, toConv_pointInv, mul_inv_cancel, act_apply]
  exact s.coaction.rid_lTensor_counit_coact x⟩

/-- The derivation that generates a scaling. -/
def euler (s : Scaling P) : Derivation ℂ A A :=
  Derivation.mk' (s.coaction.infinitesimal derivativeAtOne) fun a b ↦ by
    rw [s.isAlgebraCoaction.infinitesimal_mul isPointDerivation_derivativeAtOne, smul_eq_mul,
      smul_eq_mul]
    ring

/-- The generator of a scaling multiplies a function by its weight. -/
theorem euler_apply (s : Scaling P) {a : A} {n : ℤ} (h : ∀ t, s.act t a = t (T n) • a) :
    s.euler a = (n : ℂ) • a := by
  have := smooth_of_finiteType_of_charZero ℂ (LaurentPolynomial ℂ)
  have hco : s.coaction.coact a = a ⊗ₜ T n := RightComodule.tensor_ext_of_forall_point fun t ↦ by
    rw [← RightComodule.formAction_apply, ← act_apply, h]
    simp
  show TensorProduct.rid ℂ A (derivativeAtOne.lTensor A (s.coaction.coact a)) = _
  rw [hco, LinearMap.lTensor_tmul, ← one_mul (T n), ← map_one C, derivativeAtOne_C_mul_T, one_mul,
    TensorProduct.rid_tmul]

end Scaling

namespace Correspondence

variable {G H : ComplexAlgebraicGroup} (X : Correspondence G H)

/-- A Casimir function of non-zero weight on a correspondence vanishes. -/
theorem eq_zero_of_bracket_eq_zero {c : X.carrier} (hc : ∀ a, X.poisson.bracket a c = 0) {n : ℤ}
    (hn : n ≠ 0) (h : ∀ t, X.scaling.act t c = t (T n) • c) : c = 0 := by
  have := X.isSymplectic.isReduced
  have hD := derivation_eq_zero_of_bracket_eq_zero X.isHolonomic hc X.scaling.euler
  rw [X.scaling.euler_apply h] at hD
  exact (smul_eq_zero.mp hD).resolve_left (Int.cast_ne_zero.mpr hn)

/-- A moment map of the weight of the symplectic form is determined by the action. -/
theorem comoment_eq {K : ComplexAlgebraicGroup} (a b : HamiltonianAction X.poisson K)
    (hab : ∀ k x, a.act k x = b.act k x)
    (ha : ∀ t ζ, X.scaling.act t (a.comoment ζ) = t (T 2) • a.comoment ζ)
    (hb : ∀ t ζ, X.scaling.act t (b.comoment ζ) = t (T 2) • b.comoment ζ) :
    a.comoment = b.comoment := by
  have := smooth_of_finiteType_of_charZero ℂ K.functions
  refine LinearMap.ext fun ζ ↦ sub_eq_zero.mp
    (X.eq_zero_of_bracket_eq_zero (fun x ↦ ?_) two_ne_zero fun t ↦ ?_)
  · have hco : a.coaction.coact x = b.coaction.coact x :=
      RightComodule.tensor_ext_of_forall_point fun k ↦ by
        simpa only [HamiltonianAction.act_eq_reynolds, RightComodule.reynolds_apply] using hab k x
    have h : X.poisson.bracket (a.comoment ζ) x = X.poisson.bracket (b.comoment ζ) x := by
      rw [a.bracket_comoment, b.bracket_comoment, RightComodule.formAction_apply,
        RightComodule.formAction_apply, hco]
    rw [X.poisson.bracket_swap, map_sub, LinearMap.sub_apply, h, sub_self, neg_zero]
  · rw [map_sub, ha, hb, smul_sub]

end Correspondence

end FurtherTheorems.MooreTachikawa
