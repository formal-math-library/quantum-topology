/-
The Chern classes of the Hodge bundle as polynomials in its Chern characters.
-/
import Canon.Lemmas.GromovWitten.Proofs.HodgeValues
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# The Chern characters of the Hodge bundle

A symmetric polynomial in `g` variables has a value at the Chern roots of the Hodge bundle over the
space of stable curves of genus `g`.  The power sums of even positive degree have the value zero,
and the Chern class `λ_j` is the value of `GromovWitten.chernClassPolynomial j` at the Chern
characters of odd degree.

## Main results

* `GromovWitten.exists_hodgeClass_eq_aeval`: the Chern classes from the Chern characters.
-/

open Finset MvPolynomial StableMappingClass.Recon FurtherTheory.DeligneMumford
open StableNodalCurve (Moduli)
open scoped Nat

noncomputable section

namespace GromovWitten

/-- **Newton's identities**: the logarithm of the elementary symmetric polynomials consists of the
power sums with alternating signs. -/
theorem isExpSeq_esymm (σ : Type*) [Fintype σ] :
    IsExpSeq (fun m => (-1) ^ m * psum σ ℂ (m + 1)) (esymm σ ℂ) where
  zero := esymm_zero σ ℂ
  succ m := by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_esymm_eq_sum, mul_sum]
    refine (sum_nbij' (fun x => (x.2, x.1 + 1)) (fun a => (a.2 - 1, a.1)) (fun x hx => ?_)
      (fun a ha => ?_) (fun _ _ => rfl) (fun a ha => ?_) fun x hx => ?_).symm
    · rw [HasAntidiagonal.mem_antidiagonal] at hx
      rw [mem_filter, HasAntidiagonal.mem_antidiagonal]
      omega
    · rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
      rw [HasAntidiagonal.mem_antidiagonal]
      omega
    · rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
      exact Prod.ext rfl (by simp only; omega)
    · obtain rfl := HasAntidiagonal.mem_antidiagonal.1 hx
      have hs : (-1 : MvPolynomial σ ℂ) ^ (x.1 + x.2 + 1 + 1 + x.2) = (-1) ^ x.1 := by
        rw [show x.1 + x.2 + 1 + 1 + x.2 = x.1 + (x.2 + 1 + (x.2 + 1)) by ring, pow_add,
          Even.neg_one_pow ⟨x.2 + 1, rfl⟩, mul_one]
      rw [← mul_assoc, ← mul_assoc, ← pow_add, hs]
      ring

/-- **The Chern classes of the Hodge bundle from its Chern characters.**  The symmetric polynomials
in `g` variables have values in the cohomology of the space of stable curves of genus `g`, those of
the elementary ones being the Chern classes of the Hodge bundle.  The values of the power sums of
even positive degree are zero, and `λ_j` is the value of `chernClassPolynomial j` at the Chern
characters of odd degree, the values of the power sums over factorials. -/
theorem exists_hodgeClass_eq_aeval {g n : ℕ} (h : 2 < 2 * g + n) :
    ∃ ev : symmetricSubalgebra (Fin g) ℂ →ₐ[ℂ] evenRing (Moduli g n),
      (∀ j, ev ⟨esymm (Fin g) ℂ j, esymm_isSymmetric (Fin g) ℂ j⟩ = hodgeClass g n j) ∧
      (∀ k, ev ⟨psum (Fin g) ℂ (2 * (k + 1)), psum_isSymmetric (Fin g) ℂ _⟩ = 0) ∧
      ∀ j, hodgeClass g n j = aeval (fun k => ((2 * k + 1)! : ℂ)⁻¹ •
        ev ⟨psum (Fin g) ℂ (2 * k + 1), psum_isSymmetric (Fin g) ℂ _⟩)
          (MvPolynomial.map (algebraMap ℚ ℂ) (chernClassPolynomial j)) := by
  let ev : symmetricSubalgebra (Fin g) ℂ →ₐ[ℂ] evenRing (Moduli g n) :=
    (aeval fun i : Fin g => hodgeClass g n (i + 1)).comp
      (esymmAlgEquiv (Fin g) ℂ (Fintype.card_fin g)).symm.toAlgHom
  have h1 : ∀ j, ev ⟨esymm (Fin g) ℂ j, esymm_isSymmetric (Fin g) ℂ j⟩ = hodgeClass g n j := by
    intro j
    obtain _ | j := j
    · rw [hodgeClass_zero h, ← map_one ev]
      exact congrArg ev (Subtype.ext (esymm_zero (Fin g) ℂ))
    obtain hj | hj := lt_or_ge j g
    · have := congrArg (aeval fun i : Fin g => hodgeClass g n (i + 1))
        (esymmAlgEquiv_symm_apply (σ := Fin g) (R := ℂ) (Fintype.card_fin g) ⟨j, hj⟩)
      rwa [aeval_X] at this
    · rw [hodgeClass_eq_zero (by omega), ← map_zero ev]
      refine congrArg ev (Subtype.ext ?_)
      change esymm (Fin g) ℂ (j + 1) = 0
      rw [esymm, powersetCard_eq_empty.2 (by simpa using Nat.lt_succ_of_le hj), sum_empty]
  let s : ℕ → symmetricSubalgebra (Fin g) ℂ := fun m =>
    (-1) ^ m * ⟨psum (Fin g) ℂ (m + 1), psum_isSymmetric (Fin g) ℂ _⟩
  have h2 : IsExpSeq s fun j => ⟨esymm (Fin g) ℂ j, esymm_isSymmetric (Fin g) ℂ j⟩ := by
    refine ⟨Subtype.ext (esymm_zero (Fin g) ℂ), fun m => Subtype.ext ?_⟩
    have := (isExpSeq_esymm (Fin g)).succ m
    rw [AddSubmonoidClass.coe_finsetSum]
    exact this
  have h3 : ∀ m, logSeq (hodgeClass g n) m = ev (s m) := fun m => by
    have := congrFun (eq_logSeq_of_isExpSeq (h2.map ev)) m
    rw [this, funext h1]
  have h4 : ∀ i, Odd i → logSeq (hodgeClass g n) i = 0 := fun i hi =>
    isHodgeFamily_hodgeClass.logClass_eq_zero_of_odd isDeligneMumford_data hasFreeClasses_data hi h
  refine ⟨ev, h1, fun k => ?_, eq_aeval_chernClassPolynomial (hodgeClass_zero h) (fun k => ?_) h4⟩
  · have := h4 (2 * k + 1) (odd_two_mul_add_one k)
    rw [h3, map_mul, map_pow, map_neg, map_one, (odd_two_mul_add_one k).neg_one_pow, neg_one_mul,
      neg_eq_zero] at this
    exact this
  · rw [h3, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)), one_smul]
    simp [s]

end GromovWitten
