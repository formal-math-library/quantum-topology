import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The modular data of the semion category

The semion category has the labels `1`, `s` with `s² = 1`. Both quantum dimensions are `1`, the
unnormalised `S`-matrix has the rows `(1, 1)` and `(1, -1)`, and the twist of `s` is `i`.

* `Published3.ModularData.Semion.rule`: the modular fusion rule.
* `Published3.ModularData.Semion.symbol`: the modular data.
-/

namespace Published3.ModularData.Semion

open Matrix

/-- The labels `1`, `s`. -/
def labels : LabelSet (Fin 2) :=
  ⟨0, id, fun _ => rfl, rfl⟩

/-- The square root of the global dimension `2`. -/
noncomputable def order : ℂ :=
  (Real.sqrt 2 : ℝ)

/-- The square of the total quantum order is `2`. -/
theorem order_mul_self : order * order = 2 := by
  rw [order, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]

/-- The total quantum order is not zero. -/
theorem order_ne_zero : order ≠ 0 := fun h => by
  have h1 := order_mul_self
  rw [h, mul_zero] at h1
  exact two_ne_zero h1.symm

/-- The unnormalised `S`-matrix of the semion category. -/
def sSem : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; 1, -1]

/-- `S̃² = 2`. -/
theorem sSem_mul_self : sSem * sSem = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sSem] <;> norm_num

/-- `S̃` is real and symmetric. -/
theorem star_sSem : star sSem = sSem := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sSem]

/-- The total quantum order is the square root of `2`. -/
theorem sqrt_sum_sSem_sq :
    ((Real.sqrt (∑ i, sSem i labels.unit ^ 2).re : ℝ) : ℂ) = order := by
  have h : ∑ i, sSem i labels.unit ^ 2 = 2 := by
    simp [sSem, labels, Fin.sum_univ_two]
    norm_num
  rw [h]
  simp [order]

/-- The normalised `S`-matrix squares to `1`. -/
theorem inv_order_smul_sSem_sq : (order⁻¹ • sSem) * (order⁻¹ • sSem) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, sSem_mul_self, smul_smul, smul_smul, ← order_mul_self,
    ← mul_inv, inv_mul_cancel₀ (mul_ne_zero order_ne_zero order_ne_zero), one_smul]

/-- The modular fusion rule of the semion category. -/
noncomputable def rule : ModularFusionRule labels where
  N i := Matrix.of fun j k => if k = i + j then 1 else 0
  sTilde := sSem
  sTilde_unit_unit := rfl
  sTilde_dual i j := (congrFun (congrFun star_sSem i) j).symm.trans (by
    fin_cases i <;> fin_cases j <;> rfl)
  sTilde_ne_zero i := by fin_cases i <;> exact one_ne_zero
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  unitary := by
    rw [sqrt_sum_sSem_sq, mem_unitaryGroup_iff, star_smul, star_sSem, star_inv₀,
      show star order = order from Complex.conj_ofReal _, inv_order_smul_sSem_sq]
  verlinde i := by
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [sSem, labels, Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply]

/-- The `T`-matrix of the semion category. -/
noncomputable def tSem : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![1, Complex.I]

/-- The modular relation for `S̃` and `T`. -/
theorem sSem_mul_tSem_cube :
    (sSem * tSem) ^ 3 = ((1 + Complex.I) * 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := Complex.I_sq
  have h1 : sSem * tSem = !![1, Complex.I; 1, -Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sSem, tSem, Matrix.mul_apply, Fin.sum_univ_two]
  rw [pow_three, h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  all_goals first | linear_combination h | linear_combination -h

/-- The modular data of the semion category. -/
noncomputable def symbol : ModularSymbol labels where
  toModularFusionRule := rule
  S := order⁻¹ • sSem
  T := tSem
  sTilde_eq := by
    have h : ((order⁻¹ • sSem) 0 0)⁻¹ = order := by simp [sSem]
    change sSem = ((order⁻¹ • sSem) 0 0)⁻¹ • order⁻¹ • sSem
    rw [h, smul_smul, mul_inv_cancel₀ order_ne_zero, one_smul]
  N_nat i j k := ⟨if k = i + j then 1 else 0, by
    change (if k = i + j then (1 : ℚ) else 0) = _
    split_ifs <;> simp⟩
  isDiag_T := isDiag_diagonal _
  T_unit := rfl
  modular_rel := by
    have h1 : ∑ i, tSem i i * sSem i 0 ^ 2 = 1 + Complex.I := by
      simp [tSem, sSem, Fin.sum_univ_two]
    have h2 : (order⁻¹ • sSem) 0 0 = order⁻¹ := by simp [sSem]
    change (order⁻¹ • sSem * tSem) ^ 3 =
      ((∑ i, tSem i i * sSem i 0 ^ 2) * (order⁻¹ • sSem) 0 0) • (order⁻¹ • sSem) ^ 2
    rw [pow_two (order⁻¹ • sSem), inv_order_smul_sSem_sq, h1, h2, Matrix.smul_mul, smul_pow,
      sSem_mul_tSem_cube, smul_smul, ← order_mul_self]
    have h3 := order_ne_zero
    congr 1
    field_simp
  S_sq := by
    rw [pow_two, inv_order_smul_sSem_sq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LabelSet.chargeConjugation, labels]
  norm_T i := by fin_cases i <;> simp [tSem]
  T_dual _ := rfl

end Published3.ModularData.Semion
