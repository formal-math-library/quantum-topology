import Canon.Lemmas.SpectralFlow.RegularOperator
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Symmetric operators with bounded terms

A bounded symmetric term does not change the spectrum of an elliptic operator much: almost all small
shifts of the operator are bounded below.

## Main results

* `FurtherProofs.Orbifold.exists_gap_add_term`
-/

open scoped RealInnerProductSpace Topology
open Filter UniformSpace Module

noncomputable section

namespace FurtherProofs.Orbifold

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {D : End ℝ S}
  {B : Completion S →L[ℝ] Completion S}

private theorem norm_apply_le (s : ℝ) (v : S) :
    ‖D v‖ ≤ ‖(D v : Completion S) + B v + s • (v : Completion S)‖ + (‖B‖ + |s|) * ‖v‖ := by
  have h₁ := B.le_opNorm v
  have h₂ : ‖s • (v : Completion S)‖ = |s| * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs, Completion.norm_coe]
  rw [Completion.norm_coe] at h₁
  rw [← Completion.norm_coe (D v), add_mul, ← h₂]
  have h₃ := norm_sub_le ((D v : Completion S) + B v + s • (v : Completion S))
    (B v + s • (v : Completion S))
  have h₄ := norm_add_le (B v) (s • (v : Completion S))
  rw [add_assoc, add_sub_cancel_right] at h₃
  rw [add_assoc]
  linarith

/-- If a shift is not bounded below, then it tends to zero on some converging unit vectors. -/
private theorem exists_tendsto_of_not_bounded (hD : SpectralFlow.RegularOperator D) {s : ℝ}
    (hs : ∀ c > 0, ∃ v : S, ‖(D v : Completion S) + B v + s • (v : Completion S)‖ < c * ‖v‖) :
    ∃ (x : Completion S) (u : ℕ → S), (∀ n, ‖u n‖ = 1) ∧
      Tendsto (fun n => (u n : Completion S)) atTop (𝓝 x) ∧
        Tendsto (fun n => (D (u n) : Completion S) + B (u n) + s • (u n : Completion S))
          atTop (𝓝 0) := by
  have h (n : ℕ) : ∃ v : S, ‖v‖ = 1 ∧
      ‖(D v : Completion S) + B v + s • (v : Completion S)‖ ≤ 1 / (n + 1 : ℝ) := by
    obtain ⟨v, hv⟩ := hs (1 / (n + 1)) (by positivity)
    have h0 : 0 < ‖v‖ := by
      by_contra! h
      rw [le_antisymm h (norm_nonneg v), mul_zero] at hv
      exact (norm_nonneg _).not_gt hv
    refine ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne'], ?_⟩
    have e : (D (‖v‖⁻¹ • v) : Completion S) + B ((‖v‖⁻¹ • v : S) : Completion S) +
        s • ((‖v‖⁻¹ • v : S) : Completion S) =
          ‖v‖⁻¹ • ((D v : Completion S) + B v + s • (v : Completion S)) := by
      rw [map_smul, Completion.coe_smul, Completion.coe_smul, map_smul, smul_add, smul_add,
        smul_comm s]
    rw [e, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ h0, mul_comm]
    exact hv.le
  choose u hu hu' using h
  obtain ⟨φ, hφ, hc⟩ := hD.exists_cauchySeq_subseq (1 + ‖B‖ + |s|) u
    (fun n => by rw [hu]; linarith [norm_nonneg B, abs_nonneg s]) fun n => by
      have h₁ := norm_apply_le (D := D) (B := B) s (u n)
      have h₂ : 1 / (n + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      rw [hu, mul_one] at h₁
      linarith [hu' n]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    ((Completion.uniformContinuous_coe S).comp_cauchySeq hc)
  exact ⟨x, u ∘ φ, fun n => hu _, hx, squeeze_zero_norm (fun n => hu' (φ n))
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)⟩

/-- **Symmetric operators with a bounded term** are bounded below after almost every small shift. -/
theorem exists_gap_add_term (hD : SpectralFlow.RegularOperator D)
    (hB : ∀ x y, ⟪B x, y⟫ = ⟪x, B y⟫) : ∃ m > 0, ∀ s : ℝ, s ≠ 0 → |s| < m → ∃ c > 0,
      ∀ v : S, c * ‖v‖ ≤ ‖(D v : Completion S) + B v + s • (v : Completion S)‖ := by
  by_contra! hno
  -- infinitely many shifts that are not bounded below
  choose! f hf₀ hf hf' using hno
  let s : ℕ → ℝ := fun n => Nat.rec (f 1) (fun _ t => f |t|) n
  have hs₀ (n : ℕ) : s n ≠ 0 := by
    induction n with
    | zero => exact hf₀ 1 one_pos
    | succ n ih => exact hf₀ _ (abs_pos.2 ih)
  have hs₁ : StrictAnti fun n => |s n| :=
    strictAnti_nat_of_succ_lt fun n => hf _ (abs_pos.2 (hs₀ n))
  have hs₂ (n : ℕ) : |s n| ≤ 1 := (hs₁.antitone n.zero_le).trans (hf 1 one_pos).le
  have hs₃ (n : ℕ) := exists_tendsto_of_not_bounded hD (B := B) (s := s n) (by
    cases n with
    | zero => exact hf' 1 one_pos
    | succ n => exact hf' _ (abs_pos.2 (hs₀ n)))
  choose x u hu hx hA using hs₃
  -- their limits are orthogonal
  have hx₁ (n : ℕ) : ‖x n‖ = 1 := by
    refine tendsto_nhds_unique (hx n).norm ?_
    simp only [Completion.norm_coe, hu]
    exact tendsto_const_nhds
  have hx₂ (m n : ℕ) (h : m ≠ n) : ⟪x m, x n⟫ = 0 := by
    have h₁ : s m - s n ≠ 0 := sub_ne_zero.2 fun e => h (hs₁.injective (congrArg abs e))
    have h₂ := ((hA m).inner (𝕜 := ℝ) (hx n)).sub ((hx m).inner (hA n))
    have h₃ := ((hx m).inner (𝕜 := ℝ) (hx n)).const_mul (s m - s n)
    rw [inner_zero_left, inner_zero_right, sub_zero] at h₂
    refine (mul_eq_zero.1 (tendsto_nhds_unique h₃ (h₂.congr fun k => ?_))).resolve_left h₁
    have h₄ : ⟪(D (u m k) : Completion S), (u n k : Completion S)⟫ =
        ⟪(u m k : Completion S), (D (u n k) : Completion S)⟫ := by
      rw [Completion.inner_coe, Completion.inner_coe]
      exact hD.isSymmetric _ _
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hB, h₄]
    ring
  -- so vectors near them have no Cauchy subsequence
  have h (n : ℕ) : ∃ v : S, ‖v‖ = 1 ∧ ‖(v : Completion S) - x n‖ ≤ 1 / 4 ∧
      ‖(D v : Completion S) + B v + s n • (v : Completion S)‖ ≤ 1 := by
    have h₁ := (tendsto_iff_norm_sub_tendsto_zero.1 (hx n)).eventually_le_const
      (show (0 : ℝ) < 1 / 4 by norm_num)
    have h₂ := (hA n).norm.eventually_le_const (u := 1) (by rw [norm_zero]; exact one_pos)
    obtain ⟨k, h₁, h₂⟩ := (h₁.and h₂).exists
    exact ⟨u n k, hu n k, h₁, h₂⟩
  choose v hv hv₁ hv₂ using h
  obtain ⟨φ, hφ, hc⟩ := hD.exists_cauchySeq_subseq (2 + ‖B‖) v
    (fun n => by rw [hv]; linarith [norm_nonneg B]) fun n => by
      have h₁ := norm_apply_le (D := D) (B := B) (s n) (v n)
      rw [hv, mul_one] at h₁
      linarith [hv₂ n, hs₂ n]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hc (1 / 4) (by norm_num)
  have h₁ := hN N le_rfl (N + 1) N.le_succ
  have h₂ := norm_sub_sq_real (x (φ N)) (x (φ (N + 1)))
  rw [hx₁, hx₁, hx₂ _ _ (hφ N.lt_succ_self).ne] at h₂
  have h₃ : ‖x (φ N) - x (φ (N + 1))‖ < 1 := by
    rw [dist_eq_norm, ← Completion.norm_coe, Completion.coe_sub] at h₁
    have h₄ := norm_sub_le_norm_sub_add_norm_sub (x (φ N)) (v (φ N) : Completion S)
      (x (φ (N + 1)))
    have h₅ := norm_sub_le_norm_sub_add_norm_sub (v (φ N) : Completion S)
      (v (φ (N + 1)) : Completion S) (x (φ (N + 1)))
    have h₆ := hv₁ (φ N)
    rw [norm_sub_rev] at h₆
    have h₇ := hv₁ (φ (N + 1))
    simp only [Function.comp_apply] at h₁
    linarith
  nlinarith [norm_nonneg (x (φ N) - x (φ (N + 1)))]

end FurtherProofs.Orbifold
