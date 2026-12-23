import Canon.Lemmas.PowerSeries.NoncommutativeDilog

/-!
# Moving an element to the right past a quantum dilogarithm

The mirror image of `NoncommutativeDilog.dilog_mul_conj`.

## Main results

* `FurtherTheory.ClusterRealisation.mul_dilog_conj`: `u Ψ(v) = Ψ(v) (u + w)` if
  `u v - v u = (q - q⁻¹) w` and `w v = q² v w`.
-/

open Finset PowerSeries NoncommutativeDilog

namespace FurtherTheory.ClusterRealisation

variable {k : Type*} [Field k] {q : k} {A : Type*} [Ring A] [Algebra k A]

/-- Conjugation by a quantum dilogarithm from the right: `u Ψ(v) = Ψ(v) (u + w)` if
`u v - v u = (q - q⁻¹) w` and `w v = q² v w`. -/
theorem mul_dilog_conj (hq : ∀ m : ℕ, 0 < m → q ^ (2 * m) ≠ 1) (hq0 : q ≠ 0) {u v w : A⟦X⟧}
    (hv : constantCoeff v = 0) (hw : u * v - v * u = (q - q⁻¹) • w)
    (hwv : w * v = q ^ 2 • (v * w)) : u * dilog q v = dilog q v * (u + w) := by
  have hδ : q - q⁻¹ ≠ 0 := fun h => hq 1 one_pos <| by
    rw [sub_eq_zero] at h
    rw [mul_one, pow_two]
    nth_rewrite 2 [h]
    exact mul_inv_cancel₀ hq0
  have hw0 : constantCoeff w = 0 := by
    have := congrArg constantCoeff hw
    rw [map_sub, map_mul, map_mul, hv, zero_mul, mul_zero, sub_zero] at this
    rw [← coeff_zero_eq_constantCoeff_apply] at this ⊢
    rw [LinearMap.map_smul_of_tower] at this
    exact (smul_eq_zero.1 this.symm).resolve_left hδ
  have key : ∀ m, u * v ^ (m + 1) =
      v ^ (m + 1) * u + ((q ^ (2 * (m + 1)) - 1) / q) • (v ^ m * w) := by
    intro m
    induction m with
    | zero =>
      rw [zero_add, mul_one, pow_one, pow_zero, one_mul, show (q ^ 2 - 1) / q = q - q⁻¹ by
        field_simp, ← hw]
      abel
    | succ m ih =>
      rw [pow_succ v (m + 1), ← mul_assoc, ih, add_mul, smul_mul_assoc, mul_assoc, mul_assoc,
        hwv, mul_smul_comm, smul_smul, sub_eq_iff_eq_add'.1 hw, mul_add, mul_smul_comm,
        ← mul_assoc (v ^ m) v, ← pow_succ, ← mul_assoc, add_assoc, ← add_smul]
      congr 2
      field_simp
      ring
  have hpow : ∀ m, dilogCoeff q (m + 1) • (u * v ^ (m + 1)) =
      dilogCoeff q (m + 1) • (v ^ (m + 1) * u) + dilogCoeff q m • (v ^ m * w) := fun m => by
    rw [key, smul_add, smul_smul]
    congr 2
    rw [div_eq_mul_inv, ← mul_assoc, mul_comm (dilogCoeff q (m + 1)), dilogCoeff_succ hq,
      mul_comm q, mul_assoc, mul_inv_cancel₀ hq0, mul_one]
  ext n
  rw [coeff_mul_congr (f' := u) (fun _ _ => rfl) fun i hi => coeff_dilog hv (Nat.lt_succ_of_le hi),
    coeff_mul_congr (g' := u + w) (fun i hi => coeff_dilog hv (Nat.lt_succ_of_le hi))
      (fun _ _ => rfl), mul_add]
  conv_lhs => rw [mul_sum, sum_range_succ']
  conv_rhs => rw [sum_mul, sum_mul]
              rw [sum_range_succ' (fun m => _ * u), sum_range_succ (fun m => _ * w)]
  simp only [mul_smul_comm, smul_mul_assoc, hpow, sum_add_distrib, map_add, pow_zero, mul_one,
    one_mul, dilogCoeff_zero, one_smul]
  have hzero : coeff n (v ^ n * w) = 0 := by
    simpa using coeff_pow_mul_pow_eq_zero hv hw0 (a := n) (b := 1) (n := n) (by omega)
  rw [LinearMap.map_smul_of_tower, hzero, smul_zero, add_zero]
  abel

end FurtherTheory.ClusterRealisation
