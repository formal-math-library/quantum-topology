import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Modular data with the fusion rules of the cyclic group of order three

The labels are the elements `0`, `1`, `2` of the cyclic group of order `3`, and the dual of `1` is
`2`. All quantum dimensions are `1`. With `ω = exp (2 π i / 3)` the entry of the unnormalised
`S`-matrix at the labels `i` and `j` is `ω ^ (i j)`, and the twist of `1` and of `2` is `ω`.

* `Published3.ModularData.CyclicThree.rule`: the modular fusion rule.
* `Published3.ModularData.CyclicThree.symbol`: the modular data.
-/

namespace Published3.ModularData.CyclicThree

open Matrix

/-- The labels `0`, `1`, `2`, where the dual of `1` is `2`. -/
def labels : LabelSet (Fin 3) :=
  ⟨0, Neg.neg, neg_neg, neg_zero⟩

/-- The primitive third root of unity `exp (2 π i / 3)`. -/
noncomputable def omega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- `ω` is a primitive third root of unity. -/
theorem isPrimitiveRoot_omega : IsPrimitiveRoot omega 3 := by
  have h := Complex.isPrimitiveRoot_exp 3 three_ne_zero
  rwa [Nat.cast_ofNat] at h

/-- `ω` and its conjugate `ω²` are different. -/
theorem omega_sq_ne : omega ^ 2 ≠ omega := fun h =>
  isPrimitiveRoot_omega.ne_one (by norm_num)
    (mul_left_cancel₀ (isPrimitiveRoot_omega.ne_zero three_ne_zero) (by rw [← pow_two, h, mul_one]))

/-- The equation of the primitive third roots of unity. -/
theorem omega_sq_add : omega ^ 2 + omega + 1 = 0 := by
  have h := isPrimitiveRoot_omega.geom_sum_eq_zero (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  linear_combination h

/-- The conjugate of `ω` is its square. -/
theorem star_omega : star omega = omega ^ 2 := by
  have h1 : omega * star omega = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      isPrimitiveRoot_omega.norm'_eq_one three_ne_zero, one_pow, Complex.ofReal_one]
  have h2 : omega ^ 3 = 1 := isPrimitiveRoot_omega.pow_eq_one
  have h3 : omega ≠ 0 := isPrimitiveRoot_omega.ne_zero three_ne_zero
  exact mul_left_cancel₀ h3 (h1.trans (by rw [← h2]; ring))

/-- The square root of the global dimension `3`. -/
noncomputable def order : ℂ :=
  (Real.sqrt 3 : ℝ)

/-- The square of the total quantum order is `3`. -/
theorem order_mul_self : order * order = 3 := by
  rw [order, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]

/-- The total quantum order is not zero. -/
theorem order_ne_zero : order ≠ 0 := fun h => by
  have h1 := order_mul_self
  rw [h, mul_zero] at h1
  exact three_ne_zero h1.symm

/-- The unnormalised `S`-matrix, the character table of the cyclic group. -/
noncomputable def sCyc : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j => omega ^ (i.val * j.val)

/-- The entry at the labels `i` and `j` is `ω ^ (i j)`. -/
theorem sCyc_apply (i j : Fin 3) : sCyc i j = omega ^ (i.val * j.val) :=
  rfl

/-- Powers of `ω` depend on the exponent modulo `3`. -/
theorem omega_pow_eq {m n : ℕ} (h : m % 3 = n % 3) : omega ^ m = omega ^ n := by
  have h3 : omega ^ 3 = 1 := isPrimitiveRoot_omega.pow_eq_one
  rw [pow_eq_pow_mod m h3, h, ← pow_eq_pow_mod n h3]

/-- The rows of `S̃` are characters of the cyclic group. -/
theorem sCyc_add (i j a : Fin 3) : sCyc (i + j) a = sCyc i a * sCyc j a := by
  rw [sCyc_apply, sCyc_apply, sCyc_apply, ← pow_add]
  exact omega_pow_eq (by revert i j a; decide)

/-- `S̃` is symmetric. -/
theorem sCyc_comm (i j : Fin 3) : sCyc i j = sCyc j i := by
  rw [sCyc_apply, sCyc_apply, mul_comm]

/-- The entries at a label and at its dual are conjugate. -/
theorem sCyc_neg (i j : Fin 3) : sCyc i (-j) = star (sCyc i j) := by
  rw [sCyc_apply, sCyc_apply, star_pow, star_omega, ← pow_mul]
  exact omega_pow_eq (by revert i j; decide)

/-- The sum of the values of a character is `3` or `0`. -/
theorem sum_sCyc (i : Fin 3) : ∑ k, sCyc i k = if i = 0 then 3 else 0 := by
  have h := omega_sq_add
  have h4 : omega ^ 4 = omega ^ 1 := omega_pow_eq rfl
  simp only [sCyc_apply, Fin.sum_univ_three]
  fin_cases i <;> simp
  all_goals
    first
    | linear_combination
    | linear_combination h
    | linear_combination h + h4

/-- The rows of `S̃` are orthogonal and have norm `√3`. -/
theorem sCyc_mul_star : sCyc * star sCyc = (3 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  have h : ∀ k, sCyc i k * star sCyc k j = sCyc (i - j) k := fun k => by
    rw [star_apply, sCyc_comm j k, ← sCyc_neg, sCyc_comm k, sub_eq_add_neg, sCyc_add]
  rw [mul_apply, Finset.sum_congr rfl fun k _ => h k, sum_sCyc, Matrix.smul_apply, one_apply]
  simp only [sub_eq_zero, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- `S̃²` is three times the charge conjugation. -/
theorem sCyc_mul_self : sCyc * sCyc = (3 : ℂ) • labels.chargeConjugation ℂ := by
  ext i j
  have h : ∀ k, sCyc i k * sCyc k j = sCyc (i + j) k := fun k => by
    rw [sCyc_comm k, sCyc_add]
  rw [mul_apply, Finset.sum_congr rfl fun k _ => h k, sum_sCyc]
  change _ = (3 : ℂ) * if i = -j then 1 else 0
  simp only [add_eq_zero_iff_eq_neg, mul_ite, mul_one, mul_zero]

/-- The global dimension is `3`. -/
theorem sqrt_sum_sCyc_sq :
    ((Real.sqrt (∑ i, sCyc i labels.unit ^ 2).re : ℝ) : ℂ) = order := by
  have h : ∑ i, sCyc i labels.unit ^ 2 = 3 := by
    simp [sCyc, labels]
  rw [h]
  simp [order]

/-- The modular fusion rule of the cyclic group of order `3`. -/
noncomputable def rule : ModularFusionRule labels where
  N i := Matrix.of fun j k => if k = i + j then 1 else 0
  sTilde := sCyc
  sTilde_unit_unit := pow_zero omega
  sTilde_dual := sCyc_neg
  sTilde_ne_zero i := pow_ne_zero _ (isPrimitiveRoot_omega.ne_zero three_ne_zero)
  isSymm := by
    ext i j
    exact sCyc_comm j i
  unitary := by
    rw [sqrt_sum_sCyc_sq, mem_unitaryGroup_iff, star_smul, star_inv₀,
      show star order = order from Complex.conj_ofReal _, Matrix.smul_mul, Matrix.mul_smul,
      sCyc_mul_star, smul_smul, smul_smul, ← order_mul_self, ← mul_inv,
      inv_mul_cancel₀ (mul_ne_zero order_ne_zero order_ne_zero), one_smul]
  verlinde i := by
    ext a b
    have h0 : sCyc labels.unit b = 1 := (congrArg (omega ^ ·) (zero_mul b.val)).trans (pow_zero _)
    rw [mul_diagonal, mul_apply, h0, div_one, mul_comm, ← sCyc_add]
    refine (Finset.sum_eq_single (i + a) (fun k _ hk => ?_)
      fun h => absurd (Finset.mem_univ _) h).trans ?_
    · rw [map_apply, of_apply, if_neg hk, Rat.cast_zero, zero_mul]
    · rw [map_apply, of_apply, if_pos rfl, Rat.cast_one, one_mul]

/-- The `T`-matrix. -/
noncomputable def tCyc : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal ![1, omega, omega]

/-- The modular relation for `S̃` and `T`. -/
theorem sCyc_mul_tCyc_cube :
    (sCyc * tCyc) ^ 3 = (1 + 2 * omega) • (sCyc * sCyc) := by
  have h := omega_sq_add
  have h1 : sCyc * tCyc = !![1, omega, omega; 1, omega ^ 2, 1; 1, 1, omega ^ 2] := by
    ext i j
    rw [tCyc, mul_diagonal, sCyc_apply]
    fin_cases i <;> fin_cases j <;> simp
    all_goals grind
  rw [pow_three, h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, sCyc_apply]
  all_goals grind

/-- The modular data with the fusion rules of the cyclic group of order `3`. -/
noncomputable def symbol : ModularSymbol labels where
  toModularFusionRule := rule
  S := order⁻¹ • sCyc
  T := tCyc
  sTilde_eq := by
    have h : ((order⁻¹ • sCyc) 0 0)⁻¹ = order := by simp [sCyc]
    change sCyc = ((order⁻¹ • sCyc) 0 0)⁻¹ • order⁻¹ • sCyc
    rw [h, smul_smul, mul_inv_cancel₀ order_ne_zero, one_smul]
  N_nat i j k := ⟨if k = i + j then 1 else 0, by
    change (if k = i + j then (1 : ℚ) else 0) = _
    split_ifs <;> simp⟩
  isDiag_T := isDiag_diagonal _
  T_unit := rfl
  modular_rel := by
    have h1 : ∑ i, tCyc i i * sCyc i 0 ^ 2 = 1 + 2 * omega := by
      simp [tCyc, sCyc, Fin.sum_univ_three]
      ring
    have h2 : (order⁻¹ • sCyc) 0 0 = order⁻¹ := by simp [sCyc]
    change (order⁻¹ • sCyc * tCyc) ^ 3 =
      ((∑ i, tCyc i i * sCyc i 0 ^ 2) * (order⁻¹ • sCyc) 0 0) • (order⁻¹ • sCyc) ^ 2
    rw [pow_two (order⁻¹ • sCyc), h1, h2, Matrix.smul_mul, smul_pow, sCyc_mul_tCyc_cube,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  S_sq := by
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, sCyc_mul_self, smul_smul, smul_smul,
      ← order_mul_self, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero order_ne_zero order_ne_zero),
      one_smul]
  norm_T i := by
    have h := isPrimitiveRoot_omega.norm'_eq_one three_ne_zero
    fin_cases i <;> simp [tCyc, h]
  T_dual i := by fin_cases i <;> rfl

end Published3.ModularData.CyclicThree
