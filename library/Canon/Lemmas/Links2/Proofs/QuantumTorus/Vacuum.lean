import Canon.Lemmas.Skein.QuantumTorus
import Canon.Other.Proofs.Lemmas.Skein.Torus.VacuumRepresentation
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Symmetric operators on sequences and symmetric elements of the quantum torus

The proofs let pairs of integers act on two-sided sequences by Weyl operators
`Canon.Skein.Torus.Vacuum.weyl A v` and by the symmetric operators
`Canon.Skein.Torus.Vacuum.symm A v = weyl A v + weyl A (-v)`.  These operators are the images of the
generators `e v` and of the symmetric elements `e v + e (-v)` of the official quantum torus
`Skein.QuantumTorus R A Skein.detForm` under a representation.  The representation is faithful
exactly when no power `A ^ (2 * k) - 1` with `k ≠ 0` is a zero divisor.

## Main statements

* `Published2.Links.QuantumTorus.vacuum_e`: generators act by Weyl operators.
* `Published2.Links.QuantumTorus.vacuum_threaded`: symmetric elements act by symmetric operators.
* `Published2.Links.QuantumTorus.vacuum_injective_iff`: for which parameters the representation is
  faithful.
* `Published2.Links.QuantumTorus.vacuum_eq_symm_iff`: for these parameters an element of the quantum
  torus acts by a symmetric operator only if it is the symmetric element with the same exponents.
-/

open Canon.Skein.Torus Skein

noncomputable section

namespace Published2.Links.QuantumTorus

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- The representation of the official quantum torus of the determinant form on two-sided sequences
in which the generators act by the Weyl operators of the proofs. -/
def vacuum : Skein.QuantumTorus R A detForm →ₐ[R] Module.End R (ℤ → R) :=
  Skein.QuantumTorus.lift (Vacuum.weyl A)
    (fun v w => LinearMap.ext fun f => Vacuum.weyl_weyl A v w f)
    (LinearMap.ext fun f => funext fun n => by simp [Vacuum.weyl_apply, Vacuum.factor])

/-- The official generator `e v` acts by the Weyl operator of exponents `v`. -/
@[simp] theorem vacuum_e (v : ℤ × ℤ) :
    vacuum A (Skein.QuantumTorus.e A detForm v) = Vacuum.weyl A v :=
  Skein.QuantumTorus.lift_e _ _ _ v

/-- The official symmetric element `e v + e (-v)` acts by the symmetric operator of exponents `v` of
the proofs, for all integer exponents and every unit `A` of every commutative ring. -/
theorem vacuum_threaded (v : ℤ × ℤ) :
    vacuum A (Skein.QuantumTorus.threaded A detForm v : Skein.QuantumTorus R A detForm) =
      Vacuum.symm A v := by
  rw [Skein.QuantumTorus.coe_threaded, map_add, vacuum_e, vacuum_e, Vacuum.symm]

/-- Elements of a commutative ring whose differences are no zero divisors have independent
sequences of powers. -/
theorem eq_zero_of_sum_mul_pow {ι : Type*} {s : Finset ι} {c u : ι → R}
    (hu : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → u i - u j ∈ nonZeroDivisors R)
    (h : ∀ m : ℕ, ∑ i ∈ s, c i * u i ^ m = 0) : ∀ i ∈ s, c i = 0 := by
  classical
  have key : ∀ P : Polynomial R, ∑ i ∈ s, c i * P.eval (u i) = 0 := fun P => by
    simp only [Polynomial.eval_eq_sum, Polynomial.sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    rw [← mul_zero (P.coeff m), ← h m, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  intro i hi
  have h1 := key (∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (u j)))
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h1
  rw [Finset.sum_eq_single_of_mem i hi fun k hk hki => by
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hki, hk⟩) (sub_self _), mul_zero]] at h1
  exact (mem_nonZeroDivisors_iff_right.1 <| Submonoid.prod_mem _ fun j hj =>
    hu i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm) _ h1

/-- The action of an element of the quantum torus in terms of its coefficients. -/
theorem vacuum_apply (x : Skein.QuantumTorus R A detForm) (f : ℤ → R) (n : ℤ) :
    vacuum A x f n = ((Skein.QuantumTorus.basis A detForm).repr x).sum fun v c =>
      c * ((Vacuum.factor A v n : R) * f (n + v.2)) := by
  conv_lhs => rw [← (Skein.QuantumTorus.basis A detForm).linearCombination_repr x]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    Skein.QuantumTorus.basis_apply, vacuum_e, LinearMap.sum_apply, Finset.sum_apply,
    LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Vacuum.weyl_apply]

/-- The representation on sequences is faithful exactly when no `A ^ (2 * k) - 1` with `k ≠ 0` is a
zero divisor; over a domain this says that `A` is no root of unity. -/
theorem vacuum_injective_iff : Function.Injective (vacuum A) ↔
    ∀ k : ℤ, k ≠ 0 → ((A ^ (2 * k) : Rˣ) : R) - 1 ∈ nonZeroDivisors R := by
  constructor
  · intro h k hk
    refine mem_nonZeroDivisors_iff_right.2 fun c hc => ?_
    have hc1 : ∀ m : ℤ, c * ((A ^ (2 * k * m) : Rˣ) : R) = c := fun m => by
      have h0 : c * ((A ^ (2 * k) : Rˣ) : R) = c := by linear_combination hc
      have h1 : c * (((A ^ (2 * k))⁻¹ : Rˣ) : R) = c := by
        conv_lhs => rw [← h0]
        rw [mul_assoc, Units.mul_inv, mul_one]
      rw [zpow_mul]
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih => rw [zpow_add_one, Units.val_mul, ← mul_assoc, ih, h0]
      | pred m ih => rw [zpow_sub_one, Units.val_mul, ← mul_assoc, ih, h1]
    have h2 : c • Skein.QuantumTorus.e A detForm (k, 0) =
        (c * (((-1) ^ k : Rˣ) : R)) • Skein.QuantumTorus.e A detForm 0 := h <| by
      rw [map_smul, map_smul, vacuum_e, vacuum_e]
      refine LinearMap.ext fun f => funext fun n => ?_
      have := hc1 (-n)
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, Vacuum.weyl_apply,
        Vacuum.factor, add_zero, mul_zero, zero_sub, Prod.fst_zero, Prod.snd_zero, neg_zero,
        sub_zero, zpow_zero, mul_one, Units.val_one, one_mul, Units.val_mul]
      rw [show -(2 * n * k) = 2 * k * -n by ring]
      linear_combination (((-1) ^ k : Rˣ) : R) * f n * this
    have h3 := congrArg (fun x => (Skein.QuantumTorus.basis A detForm).repr x (k, 0)) h2
    simpa [← Skein.QuantumTorus.basis_apply, Finsupp.single_apply, Prod.ext_iff, hk.symm] using h3
  · intro h
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    set c := (Skein.QuantumTorus.basis A detForm).repr x with hc
    have key : ∀ (j : ℤ) (m : ℕ), ∑ v ∈ c.support with v.2 = j,
        c v * (Vacuum.factor A v 0 : R) * ((A ^ (-(2 * v.1)) : Rˣ) : R) ^ m = 0 := fun j m => by
      have h1 := vacuum_apply A x (Pi.single (m + j) 1) m
      rw [hx, LinearMap.zero_apply, Pi.zero_apply, ← hc, Finsupp.sum] at h1
      refine (Finset.sum_filter _ _).trans ((Finset.sum_congr rfl fun v _ => ?_).trans h1.symm)
      split_ifs with hv
      · rw [hv, Pi.single_eq_same, mul_one, mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
        congr 2
        simp only [Vacuum.factor, ← zpow_natCast, ← zpow_mul, mul_assoc, ← zpow_add]
        congr 2
        ring
      · rw [Pi.single_eq_of_ne (by omega), mul_zero, mul_zero]
    have h0 : c = 0 := Finsupp.ext fun w => by
      by_contra hw
      refine hw ((Vacuum.factor A w 0).isUnit.mul_left_eq_zero.1 <|
        eq_zero_of_sum_mul_pow (fun v hv v' hv' hne => ?_) (key w.2) w
          (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hw, rfl⟩))
      have h1 : v.1 - v'.1 ≠ 0 := fun h2 => hne <| Prod.ext (sub_eq_zero.1 h2)
        ((Finset.mem_filter.1 hv).2.trans (Finset.mem_filter.1 hv').2.symm)
      have h2 := h (-(v.1 - v'.1)) (neg_ne_zero.2 h1)
      have h3 : ((A ^ (-(2 * v.1)) : Rˣ) : R) - ((A ^ (-(2 * v'.1)) : Rˣ) : R) =
          ((A ^ (-(2 * v'.1)) : Rˣ) : R) * (((A ^ (2 * -(v.1 - v'.1)) : Rˣ) : R) - 1) := by
        rw [mul_sub, mul_one, ← Units.val_mul, ← zpow_add]
        congr 3
        ring
      rw [h3]
      exact mul_mem (A ^ (-(2 * v'.1))).isUnit.mem_nonZeroDivisors h2
    exact (Skein.QuantumTorus.basis A detForm).repr.map_eq_zero_iff.1 h0

/-- For these parameters the symmetric operator of exponents `v` of the proofs determines the
official symmetric element: no other element of the quantum torus acts by it. -/
theorem vacuum_eq_symm_iff
    (hA : ∀ k : ℤ, k ≠ 0 → ((A ^ (2 * k) : Rˣ) : R) - 1 ∈ nonZeroDivisors R)
    (x : Skein.QuantumTorus R A detForm) (v : ℤ × ℤ) :
    vacuum A x = Vacuum.symm A v ↔ x = Skein.QuantumTorus.threaded A detForm v := by
  rw [← vacuum_threaded, ((vacuum_injective_iff A).2 hA).eq_iff]

end Published2.Links.QuantumTorus
