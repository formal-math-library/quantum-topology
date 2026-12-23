/-
Normalised limits of matrices that degenerate.
-/
import Canon.Lemmas.Kleinian.Gluing.NormalisedEntries
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.Sequences

/-!
# Degenerate normalised limits

A sequence of matrices of determinant one has, after scaling, a subsequence with a non-zero limit.
If such a limit has all its values at one point `y` and does not annihilate it, then the matrices
have fixed points tending to `y`: the quadratics of the fixed points tend to one with a simple
root there.

## Main results

* `Kleinian.Gluing.exists_subseq_normalised`: scaling to a non-zero limit.
* `Kleinian.Gluing.exists_tendsto_fixedPoint`: the fixed points.
-/

open Complex Metric Set Filter Topology Matrix Kleinian.Deformation
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Gluing

/-- After scaling by positive numbers some subsequence has a non-zero limit. -/
theorem exists_subseq_normalised (M : ℕ → SL(2, ℂ)) :
    ∃ (ns : ℕ → ℕ) (t : ℕ → ℝ) (N : Matrix (Fin 2) (Fin 2) ℂ), StrictMono ns ∧ (∀ j, 0 < t j) ∧
      N ≠ 0 ∧ ∀ p q, Tendsto (fun j => (t j : ℂ) * M (ns j) p q) atTop (𝓝 (N p q)) := by
  let v : ℕ → Fin 2 → Fin 2 → ℂ := fun j p q => M j p q
  have hv : ∀ j, 0 < ‖v j‖ := fun j => norm_pos_iff.2 fun h => one_ne_zero (α := ℂ) <| by
    have e : ∀ p q, M j p q = 0 := fun p q => congrFun (congrFun h p) q
    have := det_entries (M j)
    simpa [e] using this.symm
  obtain ⟨L, hL, ns, hns, hlim⟩ := (isCompact_sphere (0 : Fin 2 → Fin 2 → ℂ) 1).tendsto_subseq
    (x := fun j => ‖v j‖⁻¹ • v j) fun j => by
      simp [norm_smul, (hv j).ne']
  refine ⟨ns, fun j => ‖v (ns j)‖⁻¹, Matrix.of L, hns, fun j => inv_pos.2 (hv _), fun h => ?_,
    fun p q => ?_⟩
  · have : L = 0 := funext fun p => funext fun q => congrFun (congrFun h p) q
    rw [this] at hL
    simp at hL
  · exact (tendsto_pi_nhds.1 (tendsto_pi_nhds.1 hlim p) q).congr fun j => by simp [v]

/-- A quadratic with a small constant term has a root at most twice that term over the linear
one. -/
theorem exists_root_le {A B e : ℂ} (hB : B ≠ 0) :
    ∃ u : ℂ, A * u ^ 2 + B * u + e = 0 ∧ ‖B‖ * ‖u‖ ≤ 2 * ‖e‖ := by
  rcases eq_or_ne A 0 with hA | hA
  · refine ⟨-e / B, by rw [hA]; field_simp; ring, ?_⟩
    rw [norm_div, norm_neg, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hB)]
    linarith [norm_nonneg e]
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self (B ^ 2 - 4 * A * e)
  set u₁ := (-B + d) / (2 * A)
  set u₂ := (-B - d) / (2 * A)
  have hsum : A * (u₁ + u₂) = -B := by simp only [u₁, u₂]; field_simp; ring
  have hprod : A * (u₁ * u₂) = e := by
    simp only [u₁, u₂]
    field_simp
    linear_combination hd
  wlog hle : ‖u₁‖ ≤ ‖u₂‖ generalizing d
  · refine this (-d) (by rw [hd]; ring) ?_ ?_ ?_ <;>
      simp only [u₁, u₂, sub_neg_eq_add, ← sub_eq_add_neg] at hsum hprod hle ⊢
    · linear_combination hsum
    · linear_combination hprod
    · exact (not_le.1 hle).le
  refine ⟨u₁, by linear_combination u₁ * hsum - hprod, ?_⟩
  calc ‖B‖ * ‖u₁‖ = ‖A * (u₁ + u₂)‖ * ‖u₁‖ := by rw [hsum, norm_neg]
    _ ≤ ‖A‖ * (2 * ‖u₂‖) * ‖u₁‖ := by
      rw [norm_mul]
      gcongr
      linarith [norm_add_le u₁ u₂]
    _ = 2 * ‖e‖ := by rw [← hprod, norm_mul, norm_mul]; ring

/-- **Fixed points near the value of a degenerate limit.** -/
theorem exists_tendsto_fixedPoint {Q : ℕ → SL(2, ℂ)} {t : ℕ → ℝ} {N : Matrix (Fin 2) (Fin 2) ℂ}
    (ht : ∀ j, 0 < t j) (hN : ∀ p q, Tendsto (fun j => (t j : ℂ) * Q j p q) atTop (𝓝 (N p q)))
    {y : ℂ} (h0 : N 0 0 = y * N 1 0) (h1 : N 0 1 = y * N 1 1) (hne : N 1 0 * y + N 1 1 ≠ 0) :
    ∃ p : ℕ → ℂ, Tendsto p atTop (𝓝 y) ∧ ∀ᶠ j in atTop, Q j 1 0 * p j + Q j 1 1 ≠ 0 ∧
      moebiusMap (Q j) (p j) = p j ∧ Q j ≠ 1 ∧ Q j ≠ -1 := by
  set E : ℕ → ℂ := fun j => (t j : ℂ) * fixedPolynomial (Q j) y
  set B : ℕ → ℂ := fun j => (t j : ℂ) * (2 * Q j 1 0 * y + (Q j 1 1 - Q j 0 0))
  have hE : Tendsto E atTop (𝓝 0) := by
    have h := (((hN 1 0).mul_const (y ^ 2)).add (((hN 1 1).sub (hN 0 0)).mul_const y)).sub (hN 0 1)
    rw [h0, h1, show N 1 0 * y ^ 2 + (N 1 1 - y * N 1 0) * y - y * N 1 1 = 0 by ring] at h
    exact h.congr fun j => by simp only [E, fixedPolynomial]; ring
  have hB : Tendsto B atTop (𝓝 (N 1 0 * y + N 1 1)) := by
    have h := ((hN 1 0).mul_const (2 * y)).add ((hN 1 1).sub (hN 0 0))
    rw [h0, show N 1 0 * (2 * y) + (N 1 1 - y * N 1 0) = N 1 0 * y + N 1 1 by ring] at h
    exact h.congr fun j => by simp only [B]; ring
  have hroot : ∀ j, ∃ u : ℂ, B j ≠ 0 →
      (t j : ℂ) * Q j 1 0 * u ^ 2 + B j * u + E j = 0 ∧ ‖B j‖ * ‖u‖ ≤ 2 * ‖E j‖ := fun j => by
    rcases eq_or_ne (B j) 0 with h | h
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨u, hu⟩ := exists_root_le (A := (t j : ℂ) * Q j 1 0) (e := E j) h
      exact ⟨u, fun _ => hu⟩
  choose u hu using hroot
  have hBne := hB.eventually_ne hne
  have hu0 : Tendsto u atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
      (by simpa using ((hE.norm.const_mul 2).div hB.norm (norm_ne_zero_iff.2 hne))))
    filter_upwards [hBne] with j hj
    rw [Pi.div_apply, le_div_iff₀ (norm_pos_iff.2 hj), mul_comm]
    exact (hu j hj).2
  refine ⟨fun j => y + u j, by simpa using hu0.const_add y, ?_⟩
  have hden : ∀ᶠ j in atTop, (t j : ℂ) * Q j 1 0 * (y + u j) + (t j : ℂ) * Q j 1 1 ≠ 0 :=
    ((((hN 1 0).mul (hu0.const_add y)).add (hN 1 1))).eventually_ne (by simpa using hne)
  filter_upwards [hBne, hden] with j hj hd
  have hd' : Q j 1 0 * (y + u j) + Q j 1 1 ≠ 0 := fun e => hd (by
    linear_combination (t j : ℂ) * e)
  have htj : (t j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ht j).ne'
  have hfp : fixedPolynomial (Q j) (y + u j) = 0 := by
    refine (mul_eq_zero.1 (show (t j : ℂ) * fixedPolynomial (Q j) (y + u j) = 0 from ?_)).resolve_left
      htj
    have h := (hu j hj).1
    simp only [B, E, fixedPolynomial] at h
    rw [fixedPolynomial]
    linear_combination h
  refine ⟨hd', ?_, fun e => hj ?_, fun e => hj ?_⟩
  · rw [fixedPolynomial_eq hd'] at hfp
    exact (sub_eq_zero.1 ((mul_eq_zero.1 hfp).resolve_right hd')).symm
  · simp [B, e]
  · simp [B, e]

end Kleinian.Gluing
