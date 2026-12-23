/-
The torsion of the complex of a Seifert group with three exceptional fibres.
-/
import Canon.Lemmas.Gauge.SeifertTorsion.NormalForm
import Canon.Lemmas.Torsion.Laplacian

/-!
# The torsion of a Seifert group with three exceptional fibres

The complex with the boundary matrices `boundaryOne`, `boundaryTwo` and `boundaryThree` is
acyclic, and the inverse of the absolute value of its torsion is
`∏ (3 - trace (Pᵢ ^ cᵢ)) / qᵢ`, where `pᵢ cᵢ - dᵢ qᵢ = ±1`.  If `Pᵢ ^ cᵢ` turns by the angle
`θᵢ` then `3 - trace (Pᵢ ^ cᵢ) = 4 sin ² (θᵢ / 2)` (Freed, *Reidemeister torsion, spectral
sequences, and Brieskorn spheres*).

* `Gauge.SeifertTorsion.Chains`, `Gauge.SeifertTorsion.differential`: the complex.
* `Gauge.SeifertTorsion.acyclic_and_inv_abs_torsion`: the theorem.
-/

open Matrix

namespace Gauge.SeifertTorsion

/-- The index sets of the bases of the chains in each degree. -/
abbrev Chains : ℕ → Type
  | 0 => Fin 3
  | 1 => (Fin 3 ⊕ Fin 3) ⊕ Fin 3
  | 2 => (Fin 3 ⊕ Fin 3) ⊕ Fin 3 × Fin 3
  | 3 => Fin 3 × Fin 3
  | _ + 4 => Empty

instance instFintypeChains : ∀ n, Fintype (Chains n)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | 1 => inferInstanceAs (Fintype ((Fin 3 ⊕ Fin 3) ⊕ Fin 3))
  | 2 => inferInstanceAs (Fintype ((Fin 3 ⊕ Fin 3) ⊕ Fin 3 × Fin 3))
  | 3 => inferInstanceAs (Fintype (Fin 3 × Fin 3))
  | _ + 4 => inferInstanceAs (Fintype Empty)

instance instDecidableEqChains : ∀ n, DecidableEq (Chains n)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | 1 => inferInstanceAs (DecidableEq ((Fin 3 ⊕ Fin 3) ⊕ Fin 3))
  | 2 => inferInstanceAs (DecidableEq ((Fin 3 ⊕ Fin 3) ⊕ Fin 3 × Fin 3))
  | 3 => inferInstanceAs (DecidableEq (Fin 3 × Fin 3))
  | _ + 4 => inferInstanceAs (DecidableEq Empty)

/-- The boundary matrices in all degrees. -/
def differential (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (q c : Fin 3 → ℕ) (p : Fin 3 → ℤ)
    (d : Fin 3 → ℝ) :
    ∀ n, Matrix (Chains n) (Chains (n + 1)) ℝ
  | 0 => boundaryOne P
  | 1 => boundaryTwo P q p
  | 2 => boundaryThree P q c p d
  | _ + 3 => 0

variable {P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ} {a : Fin 3 → Fin 3 → ℝ} {q : Fin 3 → ℕ}

/-- The boundary matrices form a complex. -/
theorem differential_mul_differential (hP : P 1 * P 0 * P 2 = 1) (hq : ∀ i, P i ^ q i = 1)
    (c : Fin 3 → ℕ) (p : Fin 3 → ℤ) (d : Fin 3 → ℝ) :
    ∀ n, differential P q c p d n * differential P q c p d (n + 1) = 0
  | 0 => boundaryOne_mul_boundaryTwo hP hq p
  | 1 => boundaryTwo_mul_boundaryThree hP hq c p d
  | 2 => Matrix.mul_zero _
  | _ + 3 => Matrix.mul_zero _

/-- **The torsion of a Seifert group with three exceptional fibres.**  For rotations `Pᵢ` with
axes `aᵢ`, orders dividing `qᵢ`, product `P₂ P₁ P₃ = 1` and no common fixed vector, and for
`pᵢ cᵢ - dᵢ qᵢ = ±1` and `Pᵢ ^ cᵢ ≠ 1`, the complex is acyclic and the inverse of the
absolute value of its torsion is `∏ (3 - trace (Pᵢ ^ cᵢ)) / qᵢ`. -/
theorem acyclic_and_inv_abs_torsion (hax : ∀ i, IsAxis (P i) (a i) (q i))
    (hP : P 1 * P 0 * P 2 = 1) (hfix : ∀ v, P 0 *ᵥ v = v → P 1 *ᵥ v = v → v = 0)
    (c : Fin 3 → ℕ) (p : Fin 3 → ℤ) (d : Fin 3 → ℝ)
    (hσ : ∀ i, ((p i : ℝ) * c i - d i * q i) ^ 2 = 1) (hne : ∀ i, P i ^ c i ≠ 1)
    (hM : ∀ n, differential P q c p d n * differential P q c p d (n + 1) = 0)
    {N : ℕ → ℕ} (e : ∀ n, Chains n ≃ Fin (N n)) :
    (Torsion.matrixComplex (differential P q c p d) hM).Acyclic ∧
      |Torsion.acyclicTorsion (Torsion.matrixComplex (differential P q c p d) hM)
          (Torsion.matrixBasis (differential P q c p d) hM e)|⁻¹ =
        ∏ i, (3 - (P i ^ c i).trace) / q i := by
  obtain ⟨D₁, D₂, D₃, h1, h2, h3, e0, e1, e2, hval⟩ := exists_changes hax hP hfix c p d hσ hne
  let M' : ∀ n, Matrix (Chains n) (Chains (n + 1)) ℝ := fun n => match n with
    | 0 => fromCols (fromCols 0 1) 0
    | 1 => fromBlocks (fromBlocks 1 0 0 0) 0 (fromCols 0 1) 0
    | 2 => fromRows 0 1
    | _ + 3 => 0
  have hM' : ∀ n, M' n * M' (n + 1) = 0 := by
    rintro (_ | _ | _ | n)
    · simp [M', fromCols_mul_fromBlocks]
    · simp [M', fromBlocks_mul_fromRows]
    · exact Matrix.mul_zero _
    · exact Matrix.mul_zero _
  let D : ∀ n, Matrix (Chains n) (Chains n) ℝ := fun n => match n with
    | 0 => 1
    | 1 => D₁
    | 2 => D₂
    | 3 => D₃
    | _ + 4 => 1
  have hm : ∀ i, 3 < i → N i = 0 := by
    intro i hi
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 4 := ⟨i - 4, by omega⟩
    exact (Fintype.card_fin _).symm.trans ((Fintype.card_congr (e (k + 4))).symm.trans rfl)
  have hD : ∀ n, IsUnit (D n).det := by
    rintro (_ | _ | _ | _ | n) <;> simp [D, h1, h2, h3]
  have hcomm : ∀ n, D n * M' n = differential P q c p d n * D (n + 1) := by
    rintro (_ | _ | _ | n)
    · exact (Matrix.one_mul _).trans e0
    · exact e1
    · exact e2
    · exact (Matrix.mul_zero _).trans (Matrix.zero_mul _).symm
  have hT := Torsion.acyclicTorsion_matrixComplex_conj _ hM M' hM' D hD hcomm e 3 hm
  have hstd : |Torsion.acyclicTorsion (Torsion.matrixComplex M' hM')
      (Torsion.matrixBasis M' hM' e)|⁻¹ = 1 := by
    rw [Torsion.inv_abs_acyclicTorsion_matrixComplex M' hM' e 3 hm (fun n => 1) ?_ ?_ fun n => by
      rw [det_one]; exact one_ne_zero]
    · simp
    · ext x y
      simp [M', transpose_fromCols, fromCols_mul_fromRows]
    · rintro (_ | _ | _ | n) <;> symm
      · ext ((x | x) | x) ((y | y) | y) <;>
          simp [M', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]
      · ext ((x | x) | x) ((y | y) | y) <;>
          simp [M', Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]
      · simp [M', transpose_fromRows, fromCols_mul_fromRows]
      · exact Matrix.ext fun x => Empty.elim x
  have hne : Torsion.acyclicTorsion (Torsion.matrixComplex M' hM')
      (Torsion.matrixBasis M' hM' e) ≠ 0 := fun h => by simp [h] at hstd
  refine ⟨by_contra fun hC => hne ?_, ?_⟩
  · rw [hT, Torsion.acyclicTorsion_of_not_acyclic _ hC, mul_zero]
  · rw [hT, abs_mul, mul_inv] at hstd
    rw [← hval]
    simp [Finset.prod_range_succ, D] at hstd ⊢
    have hD₂ : |D₂.det| ≠ 0 := abs_ne_zero.2 h2
    rw [abs_div, abs_mul, eq_div_iff (mul_ne_zero (abs_ne_zero.2 h1) (abs_ne_zero.2 h3))]
    linear_combination |D₂.det| * hstd -
      |D₁.det| * |D₃.det| * |Torsion.acyclicTorsion _ _|⁻¹ * mul_inv_cancel₀ hD₂

end Gauge.SeifertTorsion
