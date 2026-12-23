/-
Elements of a Fuchsian group with a common fixed point at infinity commute.
-/
import Canon.Lemmas.Hyperbolic.Jorgensen
import Canon.Lemmas.Teichmuller.Fuchsian

/-!
# Common fixed points at infinity

Two elements of a discrete subgroup of `SL₂(ℝ)` that fix one point at infinity commute.  In a
coordinate with this point at infinity their commutator is a translation, which conjugation by an
element with another fixed point would make arbitrarily small.

## Main statement

* `GarsideBaxter.HigherTeichmuller.commute_of_lowerLeft`
-/

open Filter Topology Teichmuller Matrix
open scoped MatrixGroups

namespace GarsideBaxter.HigherTeichmuller

variable {Δ : Subgroup SL(2, ℝ)}

/-- An upper triangular matrix scales the translations. -/
theorem mul_trans_mul_inv {T : SL(2, ℝ)} (h : T 1 0 = 0) (x : ℝ) :
    T * trans x * T⁻¹ = trans (T 0 0 ^ 2 * x) := by
  rw [mul_inv_eq_iff_eq_mul]
  have hdet := sl2_det T
  rw [h, mul_zero, sub_zero] at hdet
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [trans_apply, Matrix.mul_apply, Fin.sum_univ_two, h]
  linear_combination (-(T 0 0 * x)) * hdet

/-- A discrete group with a contraction towards a point at infinity has no translation there. -/
theorem eq_zero_of_trans_mem [DiscreteTopology Δ] {P A : SL(2, ℝ)} {x : ℝ} (hA : A ∈ Δ)
    (hx : P * trans x * P⁻¹ ∈ Δ) (h10 : (P⁻¹ * A * P) 1 0 = 0) (h00 : (P⁻¹ * A * P) 0 0 ^ 2 < 1) :
    x = 0 := by
  set T := P⁻¹ * A * P
  have hmem : ∀ n : ℕ, P * trans ((T 0 0 ^ 2) ^ n * x) * P⁻¹ ∈ Δ := fun n => by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      convert mul_mem (mul_mem hA ih) (inv_mem hA) using 1
      rw [pow_succ', mul_assoc (T 0 0 ^ 2), ← mul_trans_mul_inv h10]
      simp only [T]
      group
  have hlim : Tendsto (fun n : ℕ => P * trans ((T 0 0 ^ 2) ^ n * x) * P⁻¹) atTop
      (𝓝 (P * trans (0 * x) * P⁻¹)) :=
    (((continuous_trans.tendsto _).comp ((tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
      h00).mul_const x)).const_mul P).mul_const P⁻¹
  obtain ⟨n, hn⟩ := (Hyperbolic.eventually_eq_of_tendsto_of_mem_discrete hmem hlim).exists
  have h := congrArg (fun g : SL(2, ℝ) => g 0 1) (mul_left_cancel (mul_right_cancel hn))
  have hdet := sl2_det T
  rw [h10, mul_zero, sub_zero] at hdet
  have hT : T 0 0 ≠ 0 := left_ne_zero_of_mul (hdet ▸ one_ne_zero)
  simpa [trans_apply, hT] using h

/-- **Elements with a common fixed point at infinity commute.** -/
theorem commute_of_lowerLeft [DiscreteTopology Δ] {P A B : SL(2, ℝ)} (hA : A ∈ Δ) (hB : B ∈ Δ)
    (hPA : (P⁻¹ * A * P) 1 0 = 0) (hPB : (P⁻¹ * B * P) 1 0 = 0) : Commute A B := by
  set T := P⁻¹ * A * P
  set R := P⁻¹ * B * P
  have hT := sl2_det T
  have hR := sl2_det R
  rw [hPA, mul_zero, sub_zero] at hT
  rw [hPB, mul_zero, sub_zero] at hR
  by_cases h : T 0 0 ^ 2 = 1 ∧ R 0 0 ^ 2 = 1
  · have h1 : T 1 1 = T 0 0 := by linear_combination T 0 0 * hT - T 1 1 * h.1
    have h2 : R 1 1 = R 0 0 := by linear_combination R 0 0 * hR - R 1 1 * h.2
    have hTR : T * R = R * T := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hPA, hPB, h1, h2] <;> ring
    have := congrArg (fun g => P * g * P⁻¹) hTR
    simpa [T, R, mul_assoc, Commute, SemiconjBy] using this
  have hk : T * R * T⁻¹ * R⁻¹ = trans ((T * R * T⁻¹ * R⁻¹) 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [trans_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, hPA, hPB]
      linear_combination R 0 0 * R 1 1 * hT + hR
    · rfl
    · simp [trans_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, hPA, hPB]
    · simp [trans_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, hPA, hPB]
      linear_combination R 0 0 * R 1 1 * hT + hR
  set k := (T * R * T⁻¹ * R⁻¹) 0 1
  have hK : A * B * A⁻¹ * B⁻¹ = P * trans k * P⁻¹ := by
    rw [← hk]
    simp only [T, R]
    group
  have hmem : P * trans k * P⁻¹ ∈ Δ :=
    hK ▸ mul_mem (mul_mem (mul_mem hA hB) (inv_mem hA)) (inv_mem hB)
  have key : ∀ X ∈ Δ, (P⁻¹ * X * P) 1 0 = 0 → (P⁻¹ * X * P) 0 0 ^ 2 ≠ 1 → k = 0 := by
    intro X hX h10 h00
    rcases h00.lt_or_gt with h00 | h00
    · exact eq_zero_of_trans_mem hX hmem h10 h00
    · have hinv : P⁻¹ * X⁻¹ * P = (P⁻¹ * X * P)⁻¹ := by group
      generalize P⁻¹ * X * P = Y at h10 h00 hinv
      have hY := sl2_det Y
      rw [h10, mul_zero, sub_zero] at hY
      have h11 : Y 1 1 ^ 2 < 1 := by
        have h2 : Y 0 0 ^ 2 * Y 1 1 ^ 2 = 1 := by rw [← mul_pow, hY, one_pow]
        nlinarith [sq_nonneg (Y 1 1)]
      exact eq_zero_of_trans_mem (inv_mem hX) hmem
        (by rw [hinv]; simp [Matrix.adjugate_fin_two, h10])
        (by rw [hinv]; simpa [Matrix.adjugate_fin_two] using h11)
  have hk0 : k = 0 := by
    by_cases h1 : T 0 0 ^ 2 = 1
    · exact key B hB hPB fun h2 => h ⟨h1, h2⟩
    · exact key A hA hPA h1
  rw [hk0, trans_zero, mul_one, mul_inv_cancel] at hK
  exact commutatorElement_eq_one_iff_commute.1 hK

end GarsideBaxter.HigherTeichmuller
