/-
The residue of a Nahm pole cannot be reflected.
-/
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# A triple of `su(2)` is not carried to its reflection

Let `t₀, t₁, t₂` satisfy the relations `[t₀, t₁] = t₂` and cyclically.  Conjugates of them satisfy
the relations again, and so do limits of conjugates; a combination of them by an orthogonal matrix
of determinant `-1` does not.
-/

open Filter
open scoped Matrix Topology Quaternion

namespace Published2

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]

/-- Half the imaginary units of the quaternions are independent and satisfy the relations of
`su(2)`. -/
theorem exists_quaternion_triple : ∃ t : Fin 3 → ℍ[ℝ], LinearIndependent ℝ t ∧
    t 0 * t 1 - t 1 * t 0 = t 2 ∧ t 1 * t 2 - t 2 * t 1 = t 0 ∧ t 2 * t 0 - t 0 * t 2 = t 1 := by
  let i : ℍ[ℝ] := ⟨0, 1 / 2, 0, 0⟩
  let j : ℍ[ℝ] := ⟨0, 0, 1 / 2, 0⟩
  let k : ℍ[ℝ] := ⟨0, 0, 0, 1 / 2⟩
  refine ⟨![i, j, k], Fintype.linearIndependent_iff.2 fun c hc => ?_,
    show i * j - j * i = k from ?_, show j * k - k * j = i from ?_,
    show k * i - i * k = j from ?_⟩
  · have h1 : c 0 • i + c 1 • j + c 2 • k = 0 := (Fin.sum_univ_three _).symm.trans hc
    have h2 : c 0 * (1 / 2) + c 1 * 0 + c 2 * 0 = 0 := congrArg QuaternionAlgebra.imI h1
    have h3 : c 0 * 0 + c 1 * (1 / 2) + c 2 * 0 = 0 := congrArg QuaternionAlgebra.imJ h1
    have h4 : c 0 * 0 + c 1 * 0 + c 2 * (1 / 2) = 0 := congrArg QuaternionAlgebra.imK h1
    rw [Fin.forall_fin_succ, Fin.forall_fin_two]
    exact ⟨by linarith, by simpa using h3, by simpa using h4⟩
  all_goals
    ext <;> simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
      Quaternion.imK_sub, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> norm_num [i, j, k]

/-- Conjugates of an independent triple with the relations of `su(2)` do not tend to its
combinations by an orthogonal matrix of negative determinant. -/
theorem not_tendsto_reflection {t : Fin 3 → 𝔸} (h0 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h1 : t 1 * t 2 - t 2 * t 1 = t 0) (h2 : t 2 * t 0 - t 0 * t 2 = t 1)
    {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ * M = 1) (hd : M.det < 0) {l : Filter ℝ} [l.NeBot]
    {u v : ℝ → 𝔸} (huv : ∀ᶠ s in l, u s * v s = 1)
    (ht : LinearIndependent ℝ t) :
    ¬ ∀ b, Tendsto (fun s => v s * t b * u s) l (𝓝 (∑ a, M a b • t a)) := by
  intro hlim
  -- the limits satisfy the first relation
  have hrel : (∑ a, M a 0 • t a) * (∑ a, M a 1 • t a) - (∑ a, M a 1 • t a) * (∑ a, M a 0 • t a) =
      ∑ a, M a 2 • t a := by
    refine tendsto_nhds_unique (((hlim 0).mul (hlim 1)).sub ((hlim 1).mul (hlim 0)))
      ((hlim 2).congr' ?_)
    filter_upwards [huv] with s hs
    have h3 : ∀ x y : 𝔸, v s * x * u s * (v s * y * u s) = v s * (x * y) * u s := fun x y => by
      simp only [mul_assoc]
      rw [← mul_assoc (u s) (v s), hs, one_mul]
    rw [h3, h3, ← sub_mul, ← mul_sub, h0]
  have hsq : M.det * M.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hM
  have hdet : M.det = -1 := (mul_self_eq_one_iff.1 hsq).resolve_left fun h => by linarith
  have hadj : M.adjugate = -Mᵀ := by
    have h3 : M.adjugate * (M * Mᵀ) = -Mᵀ := by
      rw [← Matrix.mul_assoc, Matrix.adjugate_mul, hdet]
      simp
    rwa [mul_eq_one_comm.1 hM, Matrix.mul_one] at h3
  have h20 := congrFun (congrFun hadj 2) 0
  have h21 := congrFun (congrFun hadj 2) 1
  have h22 := congrFun (congrFun hadj 2) 2
  simp [Matrix.adjugate_fin_three] at h20 h21 h22
  have h4 : (∑ a, M a 0 • t a) * (∑ a, M a 1 • t a) -
      (∑ a, M a 1 • t a) * (∑ a, M a 0 • t a) =
      (M 1 0 * M 2 1 - M 2 0 * M 1 1) • (t 1 * t 2 - t 2 * t 1) +
      (M 2 0 * M 0 1 - M 0 0 * M 2 1) • (t 2 * t 0 - t 0 * t 2) +
      (M 0 0 * M 1 1 - M 1 0 * M 0 1) • (t 0 * t 1 - t 1 * t 0) := by
    simp only [Fin.sum_univ_three, mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
    module
  rw [h0, h1, h2] at h4
  have e0 : M 1 0 * M 2 1 - M 2 0 * M 1 1 = -M 0 2 := by linarith
  have e1 : M 2 0 * M 0 1 - M 0 0 * M 2 1 = -M 1 2 := by linarith
  have e2 : M 0 0 * M 1 1 - M 1 0 * M 0 1 = -M 2 2 := by linarith
  have h5 : (2 : ℝ) • ∑ a, M a 2 • t a = 0 := by
    rw [two_smul]
    refine eq_neg_iff_add_eq_zero.1 (hrel.symm.trans (h4.trans ?_))
    rw [e0, e1, e2, Fin.sum_univ_three]
    module
  have h6 := Fintype.linearIndependent_iff.1 ht _ ((smul_eq_zero.1 h5).resolve_left two_ne_zero)
  have h7 := congrFun (congrFun hM 2) 2
  simp [Matrix.mul_apply, h6] at h7

/-- If `f s / s` differs from `w / s` by a bounded term, `f s` tends to `w` as `s` tends to zero. -/
theorem tendsto_of_norm_inv_smul_sub_le {f : ℝ → 𝔸} {w : 𝔸} {C : ℝ}
    (h : ∀ s : ℝ, 0 < s → ‖s⁻¹ • f s - s⁻¹ • w‖ ≤ C) : Tendsto f (𝓝[>] 0) (𝓝 w) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun s : ℝ => s * C) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => s * C) (𝓝 0) (𝓝 (0 * C)) := (continuous_mul_const C).tendsto 0
    rw [zero_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have h1 := h s hs
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs] at h1
  exact h1

end Published2
