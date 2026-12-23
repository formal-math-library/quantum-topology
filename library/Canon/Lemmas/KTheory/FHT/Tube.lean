/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.GroupChart
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# A uniform tubular neighbourhood of a compact matrix group

For a projection `P` of the matrices on the Lie algebra, `(g, D) ↦ g (1 + D)` is injective on the
pairs with `D` small in the kernel of `P`, uniformly for the projections of bounded norm.

## Main results

* `KTheory.ConjugationTwisting.exists_tube`: the tubular neighbourhood.
* `KTheory.ConjugationTwisting.norm_smul_out`: conjugation preserves the norm of the matrices.
-/

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}

/-- Conjugation by the group preserves the operator norm. -/
theorem norm_smul_out (g : G) (A : MatrixConj G) : ‖(g • A).out‖ = ‖A.out‖ := by
  show ‖toMatrix G g * A.out * star (toMatrix G g)‖ = ‖A.out‖
  have h : toMatrix G g ∈ unitary (Matrix n n ℂ) := (g : Matrix.unitaryGroup n ℂ).2
  rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem h), CStarRing.norm_mem_unitary_mul _ h]

/-- **Uniform tubular neighbourhood.** -/
theorem exists_tube [CompactSpace G] {C : ℝ} (hC : 0 ≤ C) :
    ∃ ε > 0, ∀ P : Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ,
      (∀ A ∈ lieSubmodule G, P A = A) → (∀ A, ‖P A‖ ≤ C * ‖A‖) →
      ∀ (g g' : G) (D D' : Matrix n n ℂ), P D = 0 → P D' = 0 → ‖D‖ < ε → ‖D'‖ < ε →
        toMatrix G g * (1 + D) = toMatrix G g' * (1 + D') → g = g' ∧ D = D' := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℝ _
  obtain ⟨log, hmem, hlog1, -, hexp, hdiff⟩ := Gauge.exists_log isClosed_matrixSubmonoid
    exists_inv_matrixSubmonoid (lieSubmodule G) fun _ => mem_lieSubmodule
  set η : ℝ := 1 / (4 * (C + 1)) with hηd
  have hη : 0 < η := by positivity
  have hder : HasFDerivAt (exp : Matrix n n ℂ → Matrix n n ℂ) (1 : _ →L[ℝ] _) 0 :=
    (hasStrictFDerivAt_exp_zero (𝕂 := ℝ)).hasFDerivAt
  have hsmall : ∀ᶠ M in 𝓝 (1 : Matrix n n ℂ),
      M ∈ matrixSubmonoid G → exp (log M) = M ∧ ‖M - 1 - log M‖ ≤ η * ‖log M‖ := by
    have hlim : Tendsto log (𝓝 1) (𝓝 0) := hlog1 ▸ hdiff.self_of_nhds.continuousAt.tendsto
    filter_upwards [hexp, hlim.eventually (hder.isLittleO.def hη)] with M hM hM' hmemM
    refine ⟨hM hmemM, ?_⟩
    rw [hM hmemM] at hM'
    simpa using hM'
  obtain ⟨ρ, hρ, hρM⟩ := Metric.eventually_nhds_iff.1 hsmall
  refine ⟨min (min (1 / 2) (ρ / 4)) η, lt_min (lt_min one_half_pos (by positivity)) hη,
    fun P hP hPC g g' D D' hD hD' hn hn' h => ?_⟩
  obtain ⟨⟨hn2, hnρ⟩, hnη⟩ := (lt_min_iff.1 hn).imp_left lt_min_iff.1
  have hnρ' : ‖D'‖ < ρ / 4 := (lt_min_iff.1 (lt_min_iff.1 hn').1).2
  set M := toMatrix G (g'⁻¹ * g) with hMd
  have hmul : M * (1 + D) = 1 + D' := by
    rw [hMd, toMatrix_mul, toMatrix_inv, mul_assoc, h, ← mul_assoc, star_toMatrix_mul, one_mul]
  have hsub : (M - 1) * (1 + D) = D' - D := by rw [sub_mul, hmul, one_mul]; abel
  have hM1 : ‖M - 1‖ < ρ := by
    have e : M - 1 = D' - D - (M - 1) * D := by rw [← hsub, mul_add, mul_one]; abel
    have h1 : ‖M - 1‖ ≤ ‖D'‖ + ‖D‖ + ‖M - 1‖ * ‖D‖ := calc
      ‖M - 1‖ = ‖D' - D - (M - 1) * D‖ := by rw [← e]
      _ ≤ ‖D' - D‖ + ‖(M - 1) * D‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (norm_sub_le _ _) (norm_mul_le _ _)
    nlinarith [norm_nonneg (M - 1)]
  obtain ⟨hexpM, hest⟩ := hρM (y := M) (by rwa [dist_eq_norm]) (Submonoid.mem_map.2
    ⟨((g'⁻¹ * g : G) : Matrix.unitaryGroup n ℂ), (g'⁻¹ * g).2, rfl⟩)
  set Z := log M with hZd
  have hPz : Z = -P ((M - 1 - Z) * (1 + D) + Z * D) := by
    have e : (M - 1) * (1 + D) = Z + ((M - 1 - Z) * (1 + D) + Z * D) := by
      simp only [sub_mul, mul_add, mul_one]
      abel
    have h0 := congrArg P (e.symm.trans hsub)
    rw [map_add, hP Z (hmem M), map_sub, hD, hD', sub_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hZ : ‖Z‖ = 0 := by
    have h1 : ‖(M - 1 - Z) * (1 + D) + Z * D‖ ≤ η * ‖Z‖ * 2 + ‖Z‖ * η := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left hnη.le (norm_nonneg _))))
      rw [mul_add, mul_one]
      refine (norm_add_le _ _).trans ((add_le_add le_rfl (norm_mul_le _ _)).trans ?_)
      nlinarith [norm_nonneg (M - 1 - Z), norm_nonneg D]
    have h2 : ‖Z‖ ≤ C * (η * ‖Z‖ * 2 + ‖Z‖ * η) := calc
      ‖Z‖ = ‖P ((M - 1 - Z) * (1 + D) + Z * D)‖ := by rw [← norm_neg Z, hPz, neg_neg, ← hPz]
      _ ≤ C * ‖(M - 1 - Z) * (1 + D) + Z * D‖ := hPC _
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hC
    have h3 : C * η * 4 < 1 := by
      rw [hηd, mul_one_div, div_mul_eq_mul_div, div_lt_one (by positivity)]
      linarith
    nlinarith [norm_nonneg Z]
  have hM : M = 1 := by rw [← hexpM, norm_eq_zero.1 hZ, exp_zero]
  refine ⟨(inv_mul_eq_one.1 (injective_toMatrix (hM.trans rfl))).symm, ?_⟩
  rw [hM, one_mul] at hmul
  exact add_left_cancel hmul

end KTheory.ConjugationTwisting
