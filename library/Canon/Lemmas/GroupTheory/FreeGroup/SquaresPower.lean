/-
Proper powers of `x ^ 2 * y ^ 2` are not in the orbit of `x ^ A * y ^ B`.
-/
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Proper powers of `x ^ 2 * y ^ 2`

Send `x` to an upper and `y` to a lower triangular matrix, the latter with a parameter. The trace
of `x ^ A * y ^ B` is linear in the parameter for nonzero `A`, `B`, while the degree of the trace
of an `n`th power is a multiple of `n`. So `x ^ 2 * y ^ 2` has no proper power in the orbit of
`x ^ A * y ^ B`; for one exponent zero its abelianisation gives `A` twice as large as `n`.

## Main statements

* `FreeGroup.not_isConj_pow_of_squares`

This file contains lemmas and auxiliary definitions only.
-/

open Matrix Polynomial

namespace FreeGroup

/-- An upper triangular matrix with eigenvalues `2 ^ z` and `2 ^ (-z)`. -/
private noncomputable def upperHom :
    Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℚ[X] where
  toFun z := ⟨!![C ((2 : ℚ) ^ z.toAdd), C (((2 : ℚ) ^ z.toAdd - (2 : ℚ) ^ (-z.toAdd)) * (2 / 3));
    0, C ((2 : ℚ) ^ (-z.toAdd))], by
    rw [det_fin_two_of, mul_zero, sub_zero, ← C_mul, ← zpow_add₀ (by norm_num), add_neg_cancel,
      zpow_zero, C_1]⟩
  map_one' := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := SpecialLinearGroup.ext _ _ fun i j => by
    change _ = (_ * _ : Matrix (Fin 2) (Fin 2) ℚ[X]) i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, zpow_add₀ (show (2 : ℚ) ≠ 0 by norm_num),
        mul_comm]
    ring

/-- A lower triangular matrix with eigenvalues `3 ^ z` and `3 ^ (-z)`, linear in the parameter. -/
private noncomputable def lowerHom :
    Multiplicative ℤ →* SpecialLinearGroup (Fin 2) ℚ[X] where
  toFun z := ⟨!![C ((3 : ℚ) ^ z.toAdd), 0;
    C (((3 : ℚ) ^ z.toAdd - (3 : ℚ) ^ (-z.toAdd)) * (3 / 8)) * X, C ((3 : ℚ) ^ (-z.toAdd))], by
    rw [det_fin_two_of, zero_mul, sub_zero, ← C_mul, ← zpow_add₀ (by norm_num), add_neg_cancel,
      zpow_zero, C_1]⟩
  map_one' := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' u v := SpecialLinearGroup.ext _ _ fun i j => by
    change _ = (_ * _ : Matrix (Fin 2) (Fin 2) ℚ[X]) i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, zpow_add₀ (show (3 : ℚ) ≠ 0 by norm_num),
        mul_comm]
    ring

/-- The trace of an element of the special linear group of degree two. -/
private noncomputable def slTrace (g : SpecialLinearGroup (Fin 2) ℚ[X]) : ℚ[X] :=
  Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℚ[X])

/-- The trace of a product of the two matrices is linear in the parameter. -/
private theorem slTrace_mul (u v : Multiplicative ℤ) :
    slTrace (upperHom u * lowerHom v) =
      C (((2 : ℚ) ^ u.toAdd - (2 : ℚ) ^ (-u.toAdd)) * (2 / 3) *
          (((3 : ℚ) ^ v.toAdd - (3 : ℚ) ^ (-v.toAdd)) * (3 / 8))) * X +
        C ((2 : ℚ) ^ u.toAdd * (3 : ℚ) ^ v.toAdd +
          (2 : ℚ) ^ (-u.toAdd) * (3 : ℚ) ^ (-v.toAdd)) := by
  have hu : (upperHom u : Matrix (Fin 2) (Fin 2) ℚ[X]) =
      !![C ((2 : ℚ) ^ u.toAdd), C (((2 : ℚ) ^ u.toAdd - (2 : ℚ) ^ (-u.toAdd)) * (2 / 3));
        0, C ((2 : ℚ) ^ (-u.toAdd))] := rfl
  have hv : (lowerHom v : Matrix (Fin 2) (Fin 2) ℚ[X]) =
      !![C ((3 : ℚ) ^ v.toAdd), 0; C (((3 : ℚ) ^ v.toAdd - (3 : ℚ) ^ (-v.toAdd)) * (3 / 8)) * X,
        C ((3 : ℚ) ^ (-v.toAdd))] := rfl
  rw [slTrace, SpecialLinearGroup.coe_mul, hu, hv, mul_fin_two, trace_fin_two_of]
  simp only [_root_.map_mul, _root_.map_add]
  ring

/-- The trace is the same on conjugates. -/
private theorem slTrace_eq_of_isConj {g h : SpecialLinearGroup (Fin 2) ℚ[X]} (e : IsConj g h) :
    slTrace g = slTrace h := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 e
  rw [slTrace, slTrace, SpecialLinearGroup.coe_mul, trace_mul_comm, ← SpecialLinearGroup.coe_mul,
    inv_mul_cancel_left]

/-- The degree of the trace of a power is the multiple of the degree. -/
private theorem natDegree_slTrace_pow (g : SpecialLinearGroup (Fin 2) ℚ[X]) (n : ℕ) :
    (slTrace (g ^ n)).natDegree = n * (slTrace g).natDegree := by
  have hrec : ∀ n : ℕ,
      slTrace (g ^ (n + 2)) = slTrace g * slTrace (g ^ (n + 1)) - slTrace (g ^ n) := by
    intro n
    have hd := g.2
    rw [det_fin_two] at hd
    simp only [slTrace, trace_fin_two, pow_succ _ (n + 1), pow_succ _ n,
      SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination (-((↑(g ^ n) : Matrix (Fin 2) (Fin 2) ℚ[X]) 0 0 +
      (↑(g ^ n) : Matrix (Fin 2) (Fin 2) ℚ[X]) 1 1)) * hd
  induction n using Nat.twoStepInduction with
  | zero => simp [slTrace]
  | one => simp
  | more n ih0 ih1 =>
    rw [hrec]
    rcases Nat.eq_zero_or_pos (slTrace g).natDegree with hd | hd
    · rw [hd, mul_zero] at ih0 ih1 ⊢
      refine Nat.le_zero.1 ((natDegree_sub_le _ _).trans (max_le ?_ ih0.le))
      exact natDegree_mul_le.trans (by simp [hd, ih1])
    · have hne : ∀ {p : ℚ[X]}, 0 < p.natDegree → p ≠ 0 := fun h h0 => by simp [h0] at h
      have hm : (slTrace g * slTrace (g ^ (n + 1))).natDegree =
          (n + 2) * (slTrace g).natDegree := by
        rw [natDegree_mul (hne hd) (hne (by rw [ih1]; positivity)), ih1]
        ring
      rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [ih0, hm]; nlinarith), hm]

/-- The degree of the trace of an integral power. -/
private theorem natDegree_slTrace_zpow (g : SpecialLinearGroup (Fin 2) ℚ[X]) (z : ℤ) :
    (slTrace (g ^ z)).natDegree = z.natAbs * (slTrace g).natDegree := by
  have hinv : ∀ h, slTrace h⁻¹ = slTrace h := fun h => by
    rw [slTrace, slTrace, SpecialLinearGroup.coe_inv, adjugate_fin_two, trace_fin_two_of,
      trace_fin_two, add_comm]
  rcases Int.natAbs_eq z with h | h <;> conv_lhs => rw [h]
  · rw [zpow_natCast, natDegree_slTrace_pow]
  · rw [zpow_neg, zpow_natCast, hinv, natDegree_slTrace_pow]

/-- **No proper power of `x ^ 2 * y ^ 2` is in the orbit of `x ^ A * y ^ B`.** -/
theorem not_isConj_pow_of_squares (φ : MulAut (FreeGroup (Fin 2))) (A B : ℤ) {n : ℕ} (hn : 2 ≤ n) :
    ¬IsConj ((of 0 ^ (2 : ℤ) * of 1 ^ (2 : ℤ) : FreeGroup (Fin 2)) ^ n)
      (φ (of 0 ^ A * of 1 ^ B)) := by
  intro h
  set ρ : FreeGroup (Fin 2) →* SpecialLinearGroup (Fin 2) ℚ[X] :=
    lift ![upperHom (.ofAdd 1), lowerHom (.ofAdd 1)]
  have hρ : ∀ C D : ℤ, C ≠ 0 → D ≠ 0 → (slTrace (ρ (of 0 ^ C * of 1 ^ D))).natDegree = 1 := by
    intro C D hC hD
    have h0 : ρ (of 0 ^ C) = upperHom (.ofAdd C) := by
      show lift _ _ = _
      rw [map_zpow, lift_apply_of, Matrix.cons_val_zero, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
      rfl
    have h1 : ρ (of 1 ^ D) = lowerHom (.ofAdd D) := by
      show lift _ _ = _
      rw [map_zpow, lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← map_zpow,
        ← ofAdd_zsmul, zsmul_one]
      rfl
    have hpow : ∀ {b : ℚ} {z : ℤ}, 1 < b → z ≠ 0 → b ^ z - b ^ (-z) ≠ 0 := fun hb hz e => hz (by
      have := zpow_right_injective₀ (by linarith) hb.ne' (sub_eq_zero.1 e)
      omega)
    rw [_root_.map_mul, h0, h1, slTrace_mul, natDegree_linear]
    exact mul_ne_zero (mul_ne_zero (hpow (show (1 : ℚ) < 2 by norm_num) hC) (by norm_num))
      (mul_ne_zero (hpow (show (1 : ℚ) < 3 by norm_num) hD) (by norm_num))
  by_cases hAB : A ≠ 0 ∧ B ≠ 0
  · have e := slTrace_eq_of_isConj (ρ.map_isConj (φ.symm.toMonoidHom.map_isConj h))
    simp only [MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe, MulEquiv.symm_apply_apply,
      map_pow] at e
    have d := congrArg natDegree e
    rw [natDegree_slTrace_pow, hρ A B hAB.1 hAB.2] at d
    have := Nat.eq_one_of_mul_eq_one_right d
    omega
  -- a power of a member of a basis
  obtain ⟨i, z, hz⟩ : ∃ (i : Fin 2) (z : ℤ),
      (of 0 ^ A * of 1 ^ B : FreeGroup (Fin 2)) = of i ^ z := by
    rcases not_and_or.1 hAB with hA | hB
    · exact ⟨1, B, by simp [not_not.1 hA]⟩
    · exact ⟨0, A, by simp [not_not.1 hB]⟩
  rw [hz, map_zpow] at h
  let expo : Fin 2 → (FreeGroup (Fin 2) →* Multiplicative ℤ) := fun j =>
    lift fun k => .ofAdd (if k = j then 1 else 0)
  have hexp : ∀ j, 2 * (n : ℤ) = z * (expo j (φ (of i))).toAdd := by
    intro j
    have := congrArg Multiplicative.toAdd (isConj_iff_eq.1 ((expo j).map_isConj h))
    fin_cases j <;> simp [expo] at this ⊢ <;> linarith
  have hlin : ∀ (f : FreeGroup (Fin 2) →* Multiplicative ℤ) w,
      (f w).toAdd = (expo 0 w).toAdd * (f (of 0)).toAdd + (expo 1 w).toAdd * (f (of 1)).toAdd := by
    intro f w
    induction w using FreeGroup.induction_on with
    | C1 => simp
    | of k => fin_cases k <;> simp [expo]
    | inv_of k hk => simp only [_root_.map_inv, toAdd_inv]; linear_combination -hk
    | mul u v hu hv => simp only [_root_.map_mul, toAdd_mul]; linear_combination hu + hv
  set c := (expo 0 (φ (of i))).toAdd
  have hz0 : z ≠ 0 := fun e => by
    have := hexp 0
    rw [e, zero_mul] at this
    omega
  have hc1 : (expo 1 (φ (of i))).toAdd = c :=
    mul_left_cancel₀ hz0 ((hexp 1).symm.trans (hexp 0))
  have hunit : c ∣ 1 := by
    have := hlin ((expo i).comp φ.symm.toMonoidHom) (φ (of i))
    rw [hc1] at this
    refine ⟨_, Eq.trans ?_ (this.trans (mul_add _ _ _).symm)⟩
    show _ = Multiplicative.toAdd (expo i (φ.symm (φ (of i))))
    rw [MulEquiv.symm_apply_apply]
    simp [expo]
  have hz2 : z.natAbs = 2 * n := by
    have e := congrArg Int.natAbs (hexp 0)
    rw [Int.natAbs_mul z c, Int.natAbs_of_isUnit (isUnit_of_dvd_one hunit), mul_one] at e
    omega
  have d := congrArg natDegree (slTrace_eq_of_isConj (ρ.map_isConj h))
  rw [map_pow, map_zpow, natDegree_slTrace_pow, natDegree_slTrace_zpow,
    hρ 2 2 two_ne_zero two_ne_zero, mul_one, hz2] at d
  rcases Nat.eq_zero_or_pos (slTrace (ρ (φ (of i)))).natDegree with h0 | h0
  · rw [h0, mul_zero] at d
    omega
  · nlinarith

end FreeGroup
