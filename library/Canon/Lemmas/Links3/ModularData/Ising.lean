import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract
import Canon.Lemmas.Algebra.RootOfUnityAutomorphism
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The modular symbols with the Ising fusion rules

The Ising fusion rules have the labels `1`, `σ`, `ψ` with `σ² = 1 + ψ`, `σ ψ = σ` and `ψ² = 1`. The
unnormalised `S`-matrix has the rows `(1, √2, 1)`, `(√2, 0, -√2)` and `(1, -√2, 1)`. With the twist
`-1` of `ψ` and any complex number `θ` of absolute value one as the twist of `σ` this gives a
modular symbol.

* `Published3.ModularData.Ising.rule`: the modular fusion rule.
* `Published3.ModularData.Ising.symbol θ`: the modular symbol with the twist `θ` of `σ`.
-/

namespace Published3.ModularData.Ising

open Matrix

/-- The labels `1`, `σ`, `ψ`. -/
def labels : LabelSet (Fin 3) :=
  ⟨0, id, fun _ => rfl, rfl⟩

/-- The square root of two as a complex number. -/
noncomputable def rootTwo : ℂ :=
  (Real.sqrt 2 : ℝ)

/-- The square of `√2` is `2`. -/
theorem rootTwo_sq : rootTwo ^ 2 = 2 := by
  rw [rootTwo, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two, Complex.ofReal_ofNat]

/-- The square root of two is not zero. -/
theorem rootTwo_ne_zero : rootTwo ≠ 0 := fun h => by
  have h1 := rootTwo_sq
  rw [h] at h1
  norm_num at h1

/-- The square root of two is real. -/
theorem star_rootTwo : star rootTwo = rootTwo :=
  Complex.conj_ofReal _

/-- The unnormalised `S`-matrix. -/
noncomputable def sIsing : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, rootTwo, 1; rootTwo, 0, -rootTwo; 1, -rootTwo, 1]

/-- `S̃² = 4`. -/
theorem sIsing_mul_self : sIsing * sIsing = (4 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h := rootTwo_sq
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sIsing, Matrix.mul_apply, Fin.sum_univ_three] <;>
    first | done | linear_combination h | linear_combination 2 * h | linear_combination -h

/-- `S̃` is real and symmetric. -/
theorem star_sIsing : star sIsing = sIsing := by
  have h := star_rootTwo
  rw [Complex.star_def] at h
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sIsing, h]

/-- The global quantum dimension is `4`. -/
theorem sum_sIsing_sq : ∑ i, sIsing i labels.unit ^ 2 = 4 := by
  have h := rootTwo_sq
  simp [sIsing, labels, Fin.sum_univ_three]
  linear_combination h

/-- The modular fusion rule of the Ising category. -/
noncomputable def rule : ModularFusionRule labels where
  N := ![1, !![0, 1, 0; 1, 0, 1; 0, 1, 0], !![0, 0, 1; 0, 1, 0; 1, 0, 0]]
  sTilde := sIsing
  sTilde_unit_unit := rfl
  sTilde_dual i j := (congrFun (congrFun star_sIsing i) j).symm.trans (by
    fin_cases i <;> fin_cases j <;> rfl)
  sTilde_ne_zero i := by
    fin_cases i
    · exact one_ne_zero
    · exact rootTwo_ne_zero
    · exact one_ne_zero
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  unitary := by
    have h : ((Real.sqrt (∑ i, sIsing i labels.unit ^ 2).re : ℝ) : ℂ) = 2 := by
      rw [sum_sIsing_sq, show (4 : ℂ).re = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
        Complex.ofReal_ofNat]
    rw [h, mem_unitaryGroup_iff, star_smul, star_sIsing, Matrix.smul_mul, Matrix.mul_smul,
      sIsing_mul_self, smul_smul, smul_smul, star_inv₀, star_ofNat]
    norm_num
  verlinde i := by
    have h := rootTwo_sq
    have h0 := rootTwo_ne_zero
    ext a b
    fin_cases i <;> fin_cases a <;> fin_cases b <;>
      simp [sIsing, labels, Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply] <;>
      field_simp <;> first | done | linear_combination h | linear_combination -h

/-- The `T`-matrix with the twist `θ` of `σ`. -/
def tIsing (θ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  diagonal ![1, θ, -1]

/-- The modular relation for `S̃` and `T`. -/
theorem sIsing_mul_tIsing_cube (θ : ℂ) :
    (sIsing * tIsing θ) ^ 3 = (8 * θ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  have h := rootTwo_sq
  have h1 : sIsing * tIsing θ =
      !![1, rootTwo * θ, -1; rootTwo, 0, rootTwo; 1, -(rootTwo * θ), -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sIsing, tIsing, Matrix.mul_apply, Fin.sum_univ_three]
  have h2 : (sIsing * tIsing θ) * (sIsing * tIsing θ) =
      !![2 * θ, 2 * (rootTwo * θ), 2 * θ; 2 * rootTwo, 0, -(2 * rootTwo);
        -(2 * θ), 2 * (rootTwo * θ), -(2 * θ)] := by
    rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
      first
        | done
        | linear_combination θ * h
        | linear_combination -θ * h
        | ring
  rw [pow_three, ← mul_assoc, h2, h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    first
      | done
      | linear_combination 2 * θ * h
      | linear_combination -2 * θ * h
      | linear_combination 4 * θ * h

/-- The modular symbol with the Ising fusion rules and the twist `θ` of `σ`. -/
noncomputable def symbol (θ : ℂ) (hθ : ‖θ‖ = 1) : ModularSymbol labels where
  toModularFusionRule := rule
  S := (2 : ℂ)⁻¹ • sIsing
  T := tIsing θ
  sTilde_eq := by
    have h : (((2 : ℂ)⁻¹ • sIsing) 0 0)⁻¹ = 2 := by simp [sIsing]
    change sIsing = (((2 : ℂ)⁻¹ • sIsing) 0 0)⁻¹ • (2 : ℂ)⁻¹ • sIsing
    rw [h, smul_smul, mul_inv_cancel₀ two_ne_zero, one_smul]
  N_nat i j k := ⟨(![1, !![0, 1, 0; 1, 0, 1; 0, 1, 0], !![0, 0, 1; 0, 1, 0; 1, 0, 0]] :
      Fin 3 → Matrix (Fin 3) (Fin 3) ℕ) i j k, by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [rule]⟩
  isDiag_T := isDiag_diagonal _
  T_unit := rfl
  modular_rel := by
    have h1 : ∑ i, tIsing θ i i * sIsing i 0 ^ 2 = 2 * θ := by
      have h := rootTwo_sq
      simp [tIsing, sIsing, Fin.sum_univ_three]
      linear_combination θ * h
    have h2 : ((2 : ℂ)⁻¹ • sIsing) 0 0 = 2⁻¹ := by simp [sIsing]
    change ((2 : ℂ)⁻¹ • sIsing * tIsing θ) ^ 3 =
      ((∑ i, tIsing θ i i * sIsing i 0 ^ 2) * ((2 : ℂ)⁻¹ • sIsing) 0 0) •
        ((2 : ℂ)⁻¹ • sIsing) ^ 2
    rw [h1, h2, pow_two ((2 : ℂ)⁻¹ • sIsing), Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_pow, sIsing_mul_tIsing_cube, sIsing_mul_self, smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  S_sq := by
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, sIsing_mul_self, smul_smul, smul_smul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LabelSet.chargeConjugation, labels] <;> norm_num
  norm_T i := by fin_cases i <;> simp [tIsing, hθ]
  T_dual _ := rfl

/-- The image of `√2` under an automorphism that raises the primitive eighth roots of unity to a
known power. -/
theorem map_rootTwo {σ : ℂ ≃+* ℂ} {ζ : ℂ} (hζ : ζ ^ 4 = -1) {u : ℕ} (h : σ ζ = ζ ^ u) :
    (u % 8 = 1 ∨ u % 8 = 7 → σ rootTwo = rootTwo) ∧
      (u % 8 = 3 ∨ u % 8 = 5 → σ rootTwo = -rootTwo) := by
  have h8 : ζ ^ 8 = 1 := by linear_combination (ζ ^ 4 - 1) * hζ
  have h1 : ζ ^ u = ζ ^ (u % 8) := pow_eq_pow_mod u h8
  have h2 : (ζ - ζ ^ 3) ^ 2 = rootTwo ^ 2 := by
    rw [rootTwo_sq]
    linear_combination (ζ ^ 2 - 2) * hζ
  have h3 : (u % 8 = 1 ∨ u % 8 = 7 → σ (ζ - ζ ^ 3) = ζ - ζ ^ 3) ∧
      (u % 8 = 3 ∨ u % 8 = 5 → σ (ζ - ζ ^ 3) = -(ζ - ζ ^ 3)) := by
    rw [map_sub, map_pow, h, h1]
    constructor <;> rintro (h | h) <;> rw [h]
    · ring
    · linear_combination (ζ ^ 3 - ζ ^ 17 + ζ ^ 13 - ζ ^ 9 + ζ ^ 5 - ζ) * hζ
    · linear_combination (-ζ ^ 5 + ζ) * hζ
    · linear_combination (ζ - ζ ^ 11 + ζ ^ 7 - ζ ^ 3) * hζ
  obtain h4 | h4 := sq_eq_sq_iff_eq_or_eq_neg.1 h2
  · rwa [h4] at h3
  · rw [h4, map_neg, neg_inj, neg_inj] at h3
    exact h3

/-- The normalised Gauss sum of the Ising category is the twist of the label `σ`. -/
theorem gaussSum (θ : ℂ) (hθ : ‖θ‖ = 1) : (symbol θ hθ).S labels.unit labels.unit *
    ∑ i, (symbol θ hθ).quantumDim i ^ 2 * (symbol θ hθ).twist i = θ := by
  have h := rootTwo_sq
  simp [symbol, ModularFusionRule.quantumDim, ModularSymbol.twist, rule, sIsing, tIsing, labels,
    Fin.sum_univ_three]
  linear_combination 2⁻¹ * θ * h

/-- Some field automorphism of `ℂ` does not fix `√2`. -/
theorem exists_map_rootTwo_eq_neg : ∃ σ : ℂ ≃+* ℂ, σ rootTwo = -rootTwo := by
  obtain ⟨σ, hσ⟩ := Complex.exists_ringEquiv_forall_map_eq_pow (M := 8) (u := 5) (by norm_num)
    (by norm_num)
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) (n := 4) (by norm_num)
  exact ⟨σ, (map_rootTwo hζ (hσ ζ (by linear_combination (ζ ^ 4 - 1) * hζ))).2 (Or.inr rfl)⟩

end Published3.ModularData.Ising
