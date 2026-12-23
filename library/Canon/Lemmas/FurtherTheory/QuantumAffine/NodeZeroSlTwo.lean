/-
The generators of the node 0 of the quantum loop algebra of sl(2).
-/
import Canon.Lemmas.GarsideBaxter.Baxter.EvalModule
import Canon.Lemmas.GarsideBaxter.Baxter.Restrict
import Canon.Lemmas.GarsideBaxter.Loop.Swap
import Canon.Lemmas.QuantumGroup.QuantumAffine.BorelModules

/-!
# The node `0` of `sl(2)`

In the quantum loop algebra of `sl(2)` the elements `e_0 = k⁻¹ x^-_1` and `f_0 = x^+_{-1} k` are
multiples of Beck's, and `(q - q⁻¹) [e_0, f_0] = k_0 - k_0⁻¹` with `k_0 = k⁻¹`.

## Main statements

* `FurtherTheory.SlTwoNode.smul_commutator`: the commutator of `e_0` and `f_0`.
* `FurtherTheory.SlTwoNode.eq_of_smul_commutator`: no other multiple of it is `k_0 - k_0⁻¹`.
-/

open QuantumGroup QuantumGroup.QuantumAffine _root_.QuantumAffine
open GarsideBaxter.Baxter hiding sub_inv_ne_zero
open GarsideBaxter.Loop

namespace FurtherTheory.SlTwoNode

variable {q : ℂˣ}

/-- The number `q_1` of `sl(2)` is `q`. -/
theorem qPow_eq : qPow CartanDatum.slTwo q 0 = q := by
  simp [qPow, CartanDatum.slTwo, CartanDatum.typeA, CartanDatum.ofSymm]

/-- The number `q_0` of `sl(2)` is `q`. -/
theorem nodeZero_eq :
    q ^ (CartanDatum.slTwo.rootNorm CartanDatum.slTwo.highestRoot / 2) = q := by
  rw [show CartanDatum.slTwo.rootNorm CartanDatum.slTwo.highestRoot = 2 by
    rw [CartanDatum.slTwo, CartanDatum.typeA1_highestRoot]
    decide]
  simp

/-- Beck's element `f_0` of `sl(2)` is `k x^+_{-1}`. -/
theorem fZero_eq : fZero CartanDatum.slTwo q [] 0 =
    k CartanDatum.slTwo q 1 0 * x CartanDatum.slTwo q 1 0 (-1) := by
  rw [fZero, kTheta, show (Finsupp.equivFunOnFinite.symm fun y : Fin 1 =>
    ((1 : ℤˣ) : ℤ) * pathSum [] 0 y) = Finsupp.single 0 1 from
      Finsupp.ext fun y => by simp [pathSum, Fin.eq_zero y], kMonomial_single, zpow_one]
  rfl

/-- The element `k_0` of `sl(2)` is `k⁻¹`. -/
theorem kZero_one : (Borel.kZero CartanDatum.slTwo q 1 : QuantumLoop CartanDatum.slTwo q) =
    toLoop _ q (k CartanDatum.slTwo q (-1) 0) := by
  rw [kZero_slTwo]
  rfl

/-- The element `k_0⁻¹` of `sl(2)` is `k`. -/
theorem kZero_neg_one : (Borel.kZero CartanDatum.slTwo q (-1) : QuantumLoop CartanDatum.slTwo q) =
    toLoop _ q (k CartanDatum.slTwo q 1 0) := by
  have h : (Finsupp.equivFunOnFinite.symm fun i : Fin 1 =>
      -((-1 : ℤˣ) : ℤ) * CartanDatum.slTwo.highestRoot i) = Finsupp.single 0 1 := by
    refine Finsupp.ext fun i => ?_
    rw [CartanDatum.slTwo, CartanDatum.typeA1_highestRoot]
    simp [Fin.eq_zero i]
  show toLoop CartanDatum.slTwo q (kMonomial CartanDatum.slTwo q _ : (QuantumAffine _ q)ˣ) = _
  rw [h, kMonomial_single, zpow_one]
  rfl

/-- `k⁻¹ k = 1`. -/
theorem k_inv_mul_k : toLoop _ q (k CartanDatum.slTwo q (-1) 0) *
    toLoop _ q (k CartanDatum.slTwo q 1 0) = 1 := by
  rw [← map_mul, ← map_one (toLoop CartanDatum.slTwo q)]
  exact congrArg _ (k_mul_k_neg (C := CartanDatum.slTwo) (q := q) (-1) 0)

/-- `k k⁻¹ = 1`. -/
theorem k_mul_k_inv : toLoop _ q (k CartanDatum.slTwo q 1 0) *
    toLoop _ q (k CartanDatum.slTwo q (-1) 0) = 1 := by
  rw [← map_mul, ← map_one (toLoop CartanDatum.slTwo q)]
  exact congrArg _ (k_mul_k_neg (C := CartanDatum.slTwo) (q := q) 1 0)

/-- `k x^±_r = q^{±2} x^±_r k`. -/
theorem k_mul_current (s : ℤˣ) (r : ℤ) : toLoop _ q (k CartanDatum.slTwo q 1 0) *
      toLoop _ q (x CartanDatum.slTwo q s 0 r) = ((q ^ ((s : ℤ) * 2) : ℂˣ) : ℂ) •
        (toLoop _ q (x CartanDatum.slTwo q s 0 r) * toLoop _ q (k CartanDatum.slTwo q 1 0)) := by
  rw [← map_mul, k_mul_x, map_smul, map_mul, CartanDatum.slTwo.cartan_diag, qPow_eq]

/-- `k⁻¹ x^-_1` is `q²` times Beck's `e_0`. -/
theorem toLoop_e : toLoop _ q (k CartanDatum.slTwo q (-1) 0 * x CartanDatum.slTwo q (-1) 0 1) =
    ((q ^ 2 : ℂˣ) : ℂ) • toLoop _ q (eZero CartanDatum.slTwo q [] 0) := by
  have h := congrArg (fun X => toLoop _ q (k CartanDatum.slTwo q (-1) 0) * X *
    toLoop _ q (k CartanDatum.slTwo q (-1) 0)) (k_mul_current (q := q) (-1) 1)
  simp only [← mul_assoc, k_inv_mul_k, one_mul, mul_smul_comm, smul_mul_assoc] at h
  rw [mul_assoc (_ * _), k_mul_k_inv, mul_one] at h
  rw [eZero_slTwo, map_mul, map_mul, h, smul_smul, ← Units.val_mul]
  simp

/-- `x^+_{-1} k` is `q⁻²` times Beck's `f_0`. -/
theorem toLoop_f : toLoop _ q (x CartanDatum.slTwo q 1 0 (-1) * k CartanDatum.slTwo q 1 0) =
    (((q ^ 2)⁻¹ : ℂˣ) : ℂ) • toLoop _ q (fZero CartanDatum.slTwo q [] 0) := by
  rw [fZero_eq, map_mul, map_mul, k_mul_current, smul_smul, ← Units.val_mul]
  simp

variable (hq : ¬ IsOfFinOrder q)
include hq

/-- The number `q - q⁻¹` is not zero. -/
theorem sub_inv_ne_zero : (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
  simpa only [qPow_eq] using GarsideBaxter.Baxter.sub_inv_ne_zero (C := CartanDatum.slTwo) hq

/-- **The commutator**: `(q - q⁻¹) [e_0, f_0] = k_0 - k_0⁻¹`. -/
theorem smul_commutator : ((q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ)) •
      (toLoop _ q (k CartanDatum.slTwo q (-1) 0 * x CartanDatum.slTwo q (-1) 0 1) *
          toLoop _ q (x CartanDatum.slTwo q 1 0 (-1) * k CartanDatum.slTwo q 1 0) -
        toLoop _ q (x CartanDatum.slTwo q 1 0 (-1) * k CartanDatum.slTwo q 1 0) *
          toLoop _ q (k CartanDatum.slTwo q (-1) 0 * x CartanDatum.slTwo q (-1) 0 1)) =
    (Borel.kZero CartanDatum.slTwo q 1 : QuantumLoop CartanDatum.slTwo q) -
      Borel.kZero CartanDatum.slTwo q (-1) := by
  have hcom := toLoop_x_commutator (C := CartanDatum.slTwo) (q := q) 0 (-1) 1
  rw [qPow_eq, show (-1 + 1 : ℤ) = 0 from rfl, phi_zero, phi_zero] at hcom
  have hP := k_mul_current (q := q) 1 (-1)
  have hM := k_mul_current (q := q) (-1) 1
  have hk := k_inv_mul_k (q := q)
  have hk' := k_mul_k_inv (q := q)
  rw [kZero_one, kZero_neg_one, map_mul, map_mul]
  change toLoop _ q _ * toLoop _ q _ - toLoop _ q _ * toLoop _ q _ =
    _ • (toLoop _ q _ - toLoop _ q _) at hcom
  generalize toLoop _ q (k CartanDatum.slTwo q 1 0) = K at *
  generalize toLoop _ q (k CartanDatum.slTwo q (-1) 0) = K' at *
  generalize toLoop _ q (x CartanDatum.slTwo q 1 0 (-1)) = P at *
  generalize toLoop _ q (x CartanDatum.slTwo q (-1) 0 1) = M at *
  have hMP : K * (M * P) = M * P * K := by
    rw [← mul_assoc, hM, smul_mul_assoc, mul_assoc M, hP, mul_smul_comm, smul_smul, ← mul_assoc]
    simp
  rw [mul_assoc K', ← mul_assoc M, ← hMP, ← mul_assoc K', hk, one_mul, mul_assoc P,
    ← mul_assoc K, hk', one_mul, ← neg_sub (P * M), hcom, smul_neg, smul_smul,
    mul_inv_cancel₀ (sub_inv_ne_zero hq), one_smul, neg_sub]

/-- `k_0` differs from `k_0⁻¹`. -/
theorem kZero_sub_ne_zero : (Borel.kZero CartanDatum.slTwo q 1 : QuantumLoop CartanDatum.slTwo q) -
    Borel.kZero CartanDatum.slTwo q (-1) ≠ 0 := fun h => by
  have h := congrArg (fun X => (evalCoord CartanDatum.slTwo hq 1).symm
    ((evalModule CartanDatum.slTwo hq 1).loopEnd X
      (evalCoord CartanDatum.slTwo hq 1 (Pi.single 0 1))) 0) (sub_eq_zero.1 h)
  simp only [kZero_one, kZero_neg_one, loopEnd_toLoop_apply, smul_evalCoord,
    LinearEquiv.symm_apply_apply, Matrix.mulVec_single_one] at h
  refine sub_inv_ne_zero hq (sub_eq_zero.2 ?_)
  simpa [evalRep, k, freeK, evalGen, qPow_eq] using h.symm

/-- No other multiple of `[e_0, f_0]` is `k_0 - k_0⁻¹`. -/
theorem eq_of_smul_commutator {r : ℂ} (h : r •
      (toLoop _ q (k CartanDatum.slTwo q (-1) 0 * x CartanDatum.slTwo q (-1) 0 1) *
          toLoop _ q (x CartanDatum.slTwo q 1 0 (-1) * k CartanDatum.slTwo q 1 0) -
        toLoop _ q (x CartanDatum.slTwo q 1 0 (-1) * k CartanDatum.slTwo q 1 0) *
          toLoop _ q (k CartanDatum.slTwo q (-1) 0 * x CartanDatum.slTwo q (-1) 0 1)) =
    (Borel.kZero CartanDatum.slTwo q 1 : QuantumLoop CartanDatum.slTwo q) -
      Borel.kZero CartanDatum.slTwo q (-1)) : r = (q : ℂ) - ((q⁻¹ : ℂˣ) : ℂ) := by
  refine sub_eq_zero.1 ((smul_eq_zero.1 ((sub_smul _ _ _).trans (sub_eq_zero.2
    (h.trans (smul_commutator hq).symm)))).resolve_right fun h0 => kZero_sub_ne_zero hq ?_)
  rw [← smul_commutator hq, h0, smul_zero]

end FurtherTheory.SlTwoNode
