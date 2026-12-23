import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract
import Canon.FusionRules.SmallRank
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The modular data of the Fibonacci category

The Fibonacci category has the labels `1`, `τ` with `τ² = 1 + τ`. The quantum dimension of `τ` is
the golden ratio `φ`, the unnormalised `S`-matrix has the rows `(1, φ)` and `(φ, -1)`, and the
twist of `τ` is the primitive fifth root of unity `θ` with `θ² + φ θ + 1 = 0` in the upper half
plane.

* `Published3.ModularData.Fibonacci.rule`: the modular fusion rule.
* `Published3.ModularData.Fibonacci.symbol`: the modular data.
-/

namespace Published3.ModularData.Fibonacci

open Matrix

/-- The labels `1`, `τ` of the Fibonacci rules. -/
def labels : LabelSet (Fin 2) :=
  ⟨0, id, fun _ => rfl, rfl⟩

/-- The golden ratio as a complex number. -/
noncomputable def phi : ℂ :=
  (Real.goldenRatio : ℝ)

/-- `φ² = φ + 1`. -/
theorem phi_sq : phi ^ 2 = phi + 1 := by
  rw [phi, ← Complex.ofReal_pow, Real.goldenRatio_sq, Complex.ofReal_add, Complex.ofReal_one]

/-- The golden ratio is not zero. -/
theorem phi_ne_zero : phi ≠ 0 :=
  Complex.ofReal_ne_zero.2 Real.goldenRatio_ne_zero

/-- The golden ratio is real. -/
theorem star_phi : star phi = phi :=
  Complex.conj_ofReal _

/-- The twist of `τ`: the primitive fifth root of unity with real part `-φ / 2`. -/
noncomputable def theta : ℂ :=
  ⟨-Real.goldenRatio / 2, Real.sqrt (3 - Real.goldenRatio) / 2⟩

/-- The square root in the imaginary part of the twist. -/
theorem sqrt_mul_self_aux :
    Real.sqrt (3 - Real.goldenRatio) * Real.sqrt (3 - Real.goldenRatio) = 3 - Real.goldenRatio :=
  Real.mul_self_sqrt (by linarith [Real.goldenRatio_lt_two])

/-- `θ² + φ θ + 1 = 0`. -/
theorem theta_sq : theta ^ 2 = -phi * theta - 1 := by
  have h := sqrt_mul_self_aux
  have h2 := Real.goldenRatio_sq
  have hre : phi.re = Real.goldenRatio := Complex.ofReal_re _
  have him : phi.im = 0 := Complex.ofReal_im _
  apply Complex.ext <;> simp [theta, hre, him, pow_two] <;> linarith

/-- The twist has absolute value `1`. -/
theorem norm_theta : ‖theta‖ = 1 := by
  have h := sqrt_mul_self_aux
  have h2 := Real.goldenRatio_sq
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, theta]
  linarith

/-- The square root of the global dimension `2 + φ`. -/
noncomputable def order : ℂ :=
  (Real.sqrt (2 + Real.goldenRatio) : ℝ)

/-- The square of the total quantum order is `2 + φ`. -/
theorem order_mul_self : order * order = 2 + phi := by
  rw [order, ← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [Real.goldenRatio_pos]), phi,
    Complex.ofReal_add, Complex.ofReal_ofNat]

/-- The total quantum order is not zero. -/
theorem order_ne_zero : order ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by linarith [Real.goldenRatio_pos]))

/-- The unnormalised `S`-matrix of the Fibonacci category. -/
noncomputable def sFib : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, phi; phi, -1]

/-- `S̃² = 2 + φ`. -/
theorem sFib_mul_self : sFib * sFib = (2 + phi) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := phi_sq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sFib] <;> linear_combination h

/-- `S̃` is real and symmetric. -/
theorem star_sFib : star sFib = sFib := by
  have h := star_phi
  rw [Complex.star_def] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sFib, h]

/-- The global quantum dimension is `2 + φ`. -/
theorem sum_sFib_sq : ∑ i, sFib i labels.unit ^ 2 = 2 + phi := by
  have h := phi_sq
  simp [sFib, labels, Fin.sum_univ_two]
  linear_combination h

/-- The total quantum order is the square root of `2 + φ`. -/
theorem sqrt_sum_sFib_sq :
    ((Real.sqrt (∑ i, sFib i labels.unit ^ 2).re : ℝ) : ℂ) = order := by
  rw [sum_sFib_sq]
  simp [order, phi]

/-- The modular fusion rule of the Fibonacci category. -/
noncomputable def rule : ModularFusionRule labels where
  N i := Matrix.of fun j k => (FusionRules.fibonacci i j k : ℚ)
  sTilde := sFib
  sTilde_unit_unit := rfl
  sTilde_dual i j := (congrFun (congrFun star_sFib i) j).symm.trans (by
    fin_cases i <;> fin_cases j <;> rfl)
  sTilde_ne_zero i := by
    fin_cases i
    · exact one_ne_zero
    · exact phi_ne_zero
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  unitary := by
    rw [sqrt_sum_sFib_sq, mem_unitaryGroup_iff, star_smul, star_sFib, star_inv₀,
      show star order = order from Complex.conj_ofReal _, Matrix.smul_mul, Matrix.mul_smul,
      sFib_mul_self, smul_smul, smul_smul, ← order_mul_self, ← mul_inv,
      inv_mul_cancel₀ (mul_ne_zero order_ne_zero order_ne_zero), one_smul]
  verlinde i := by
    have h := phi_sq
    have h0 := phi_ne_zero
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [sFib, labels, FusionRules.fibonacci, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.diagonal_apply] <;> field_simp <;>
        first | linear_combination h | linear_combination -h

/-- The `T`-matrix of the Fibonacci category. -/
noncomputable def tFib : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![1, theta]

/-- The modular relation for `S̃` and `T`. -/
theorem sFib_mul_tFib_cube :
    (sFib * tFib) ^ 3 = ((1 + theta * phi ^ 2) * (2 + phi)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h := phi_sq
  have h2 := theta_sq
  have h1 : sFib * tFib = !![1, phi * theta; phi, -theta] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sFib, tFib, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : (sFib * tFib) * (sFib * tFib) =
      !![1 + phi ^ 2 * theta, phi * theta - phi * theta ^ 2;
        phi - phi * theta, phi ^ 2 * theta + theta ^ 2] := by
    rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [pow_three, ← mul_assoc, h3, h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination -phi ^ 2 * h2 + h
  · linear_combination theta * phi * h2 + theta ^ 2 * phi * h
  · linear_combination phi * h2 + phi * theta * h
  · linear_combination (-theta + phi - 2 * phi ^ 2) * h2 + (theta * (phi - 1) + 2) * h

/-- The modular data of the Fibonacci category. -/
noncomputable def symbol : ModularSymbol labels where
  toModularFusionRule := rule
  S := order⁻¹ • sFib
  T := tFib
  sTilde_eq := by
    have h : ((order⁻¹ • sFib) 0 0)⁻¹ = order := by simp [sFib]
    change sFib = ((order⁻¹ • sFib) 0 0)⁻¹ • order⁻¹ • sFib
    rw [h, smul_smul, mul_inv_cancel₀ order_ne_zero, one_smul]
  N_nat i j k := ⟨FusionRules.fibonacci i j k, rfl⟩
  isDiag_T := isDiag_diagonal _
  T_unit := rfl
  modular_rel := by
    have h : (order⁻¹ • sFib) ^ 2 = 1 := by
      rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, sFib_mul_self, smul_smul, smul_smul,
        ← order_mul_self, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero order_ne_zero order_ne_zero),
        one_smul]
    have h1 : ∑ i, tFib i i * sFib i 0 ^ 2 = 1 + theta * phi ^ 2 := by
      simp [tFib, sFib, Fin.sum_univ_two]
    have h2 : (order⁻¹ • sFib) 0 0 = order⁻¹ := by simp [sFib]
    change (order⁻¹ • sFib * tFib) ^ 3 =
      ((∑ i, tFib i i * sFib i 0 ^ 2) * (order⁻¹ • sFib) 0 0) • (order⁻¹ • sFib) ^ 2
    rw [h, h1, h2, Matrix.smul_mul, smul_pow, sFib_mul_tFib_cube, smul_smul, ← order_mul_self]
    have h3 := order_ne_zero
    congr 1
    field_simp
  S_sq := by
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, sFib_mul_self, smul_smul, smul_smul,
      ← order_mul_self, ← mul_inv, inv_mul_cancel₀ (mul_ne_zero order_ne_zero order_ne_zero),
      one_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LabelSet.chargeConjugation, labels]
  norm_T i := by
    fin_cases i
    · simp [tFib]
    · simpa [tFib] using norm_theta
  T_dual _ := rfl

end Published3.ModularData.Fibonacci
