/-
The scalar by which `k_i` and a current commute.
-/
import Canon.Lemmas.QuantumAffine.Borel.Nonvanishing
import Canon.Lemmas.QuantumAffine.Transfer.LoopGenerators

/-!
# The scalar of `k_i` and a current

In finite type the currents are not zero divisors against the `k_i`, so the scalar in
`k_i x^+_{j,r} = q_i^{a_ij} x^+_{j,r} k_i` is determined.

## Main statements

* `QuantumAffine.Loop.eq_of_k_mul_x`.
-/

namespace QuantumGroup.QuantumAffine.Loop

variable {I : Type} [Fintype I] {C : CartanDatum I} {q : ℂˣ}

/-- The scalar by which `k_i` and a current commute is determined. -/
theorem eq_of_k_mul_x (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q) {i j : I} {r : ℤ} {c : ℂ}
    (h : toLoop C q (k C q 1 i) * toLoop C q (x C q 1 j r) =
      c • (toLoop C q (x C q 1 j r) * toLoop C q (k C q 1 i))) :
    c = ((qPow C q i ^ C.cartan i j : ℂˣ) : ℂ) := by
  classical
  have h1 : c • (xgen C q 1 j r * (kgen C q i : QuantumLoop C q)) =
      ((qPow C q i ^ (((1 : ℤˣ) : ℤ) * C.cartan i j) : ℂˣ) : ℂ) • (xgen C q 1 j r * kgen C q i) :=
    h.symm.trans (kgen_mul_xgen (C := C) (q := q) 1 i j r)
  rw [Units.val_one, one_mul, ← sub_eq_zero, ← sub_smul] at h1
  refine sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_right fun h2 => ?_)
  refine toLoop_x_pos_pow_ne_zero hC hq j r 1 ?_
  rw [pow_one]
  exact (Units.mul_left_eq_zero (kgen C q i)).1 h2

end QuantumGroup.QuantumAffine.Loop
