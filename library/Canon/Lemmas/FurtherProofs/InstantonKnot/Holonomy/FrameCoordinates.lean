/-
The differential of a smooth map to a Riemannian manifold in its frame.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Volume
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Differentials in the frame

The frame of a `FurtherProofs.InstantonKnot.MetricFrame` need not be continuous, but the
components of the differential of a smooth map in the frame are bounded on compact sets, since the
frame differs from smooth local frames by rotations.

## Main result

* `FurtherProofs.InstantonKnot.exists_mfderiv_eq_sum`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The differential of a smooth map in the frame is bounded near each point. -/
theorem exists_mfderiv_eq_sum_nhds [BoundarylessManifold I N] (T : MetricFrame I N n) {q : P → N}
    {p₀ : P} (hq : ∀ᶠ p in 𝓝 p₀, ContMDiffAt 𝓘(ℝ, P) I ∞ q p) :
    ∃ C : ℝ, ∀ᶠ p in 𝓝 p₀, ∀ v : P, ∃ c : Fin n → ℝ,
      mfderiv 𝓘(ℝ, P) I q p v = ∑ i, c i • T.frame i (q p) ∧ ∀ i, |c i| ≤ C * ‖v‖ := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set x₀ := q p₀
  set φ := extChartAt I x₀
  set κ := T.index x₀
  have hκ : x₀ ∈ T.source κ := T.mem_source_index x₀
  have hy₀ : φ x₀ ∈ φ.target := mem_extChartAt_target x₀
  have hinv {y : E} (hy : y ∈ φ.target) (hk : φ.symm y ∈ T.source κ) :
      ∃ Φ : (Fin n → ℝ) ≃L[ℝ] E, ∀ a, Φ a = ∑ i, a i • chartVectorField (T.gauge κ i) x₀ y := by
    obtain ⟨B, hB⟩ := T.exists_basis_chartVectorField κ x₀ hy hk
    refine ⟨B.equivFun.symm.toContinuousLinearEquiv, fun a => ?_⟩
    refine (B.equivFun_symm_apply a).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [hB]
  set L : E → (Fin n → ℝ) →L[ℝ] E := fun y =>
    ∑ i, (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight
      (chartVectorField (T.gauge κ i) x₀ y)
  have hL (y : E) (a : Fin n → ℝ) : L y a = ∑ i, a i • chartVectorField (T.gauge κ i) x₀ y := by
    simp [L]
  have hLc : ContinuousAt L (φ x₀) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 := (T.contDiffAt_chartVectorField κ i x₀ hy₀
      (by rw [extChartAt_to_inv]; exact hκ)).continuousAt
    exact ((ContinuousLinearMap.smulRightL ℝ (Fin n → ℝ) E
      (ContinuousLinearMap.proj i)).continuous.continuousAt.comp h1)
  have hd : ContDiffAt ℝ ∞ (φ ∘ q) p₀ :=
    ContMDiffAt.contDiffAt ((contMDiffAt_extChartAt (n := ∞)).comp p₀ hq.self_of_nhds)
  have hyq : ContinuousAt (φ ∘ q) p₀ := hd.continuousAt
  set G : P → P →L[ℝ] (Fin n → ℝ) := fun p => (L (φ (q p))).inverse ∘L fderiv ℝ (φ ∘ q) p
  have hG : ContinuousAt G p₀ := by
    obtain ⟨Φ, hΦ⟩ := hinv hy₀ (by rw [extChartAt_to_inv]; exact hκ)
    have h1 : (Φ : (Fin n → ℝ) →L[ℝ] E) = L (φ x₀) := by
      ext a
      exact (hΦ _).trans (hL _ _).symm
    have h2 : ContinuousAt ContinuousLinearMap.inverse (L (φ (q p₀))) :=
      h1 ▸ (contDiffAt_map_inverse (n := 1) Φ).continuousAt
    exact (h2.comp (f := fun p => L (φ (q p))) (ContinuousAt.comp (g := L) hLc hyq)).clm_comp
      (hd.continuousAt_fderiv (by simp))
  refine ⟨n * (‖G p₀‖ + 1), ?_⟩
  filter_upwards [hG.norm.eventually_lt_const (lt_add_one _), hq,
    hq.self_of_nhds.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) x₀),
    hq.self_of_nhds.continuousAt.preimage_mem_nhds ((T.isOpen_source κ).mem_nhds hκ)]
    with p hp hqp hpφ hpκ v
  have hy : φ (q p) ∈ φ.target := φ.map_source hpφ
  have hleft : φ.symm (φ (q p)) = q p := φ.left_inv hpφ
  obtain ⟨Φ, hΦ⟩ := hinv hy (by rw [hleft]; exact hpκ)
  have h1 : (Φ : (Fin n → ℝ) →L[ℝ] E) = L (φ (q p)) := by
    ext a
    exact (hΦ _).trans (hL _ _).symm
  have h2 : L (φ (q p)) (G p v) = fderiv ℝ (φ ∘ q) p v :=
    ContinuousLinearMap.IsInvertible.self_apply_inverse ⟨Φ, h1⟩ _
  have h3 : mfderiv 𝓘(ℝ, P) I q p v = ∑ i, G p v i • T.gauge κ i (q p) := by
    have h4 : q =ᶠ[𝓝 p] φ.symm ∘ (φ ∘ q) := by
      filter_upwards [hqp.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source (I := I) x₀).mem_nhds hpφ)] with p' hp'
      exact (φ.left_inv hp').symm
    have h5 : MDifferentiableAt 𝓘(ℝ, E) I φ.symm ((φ ∘ q) p) :=
      (mdifferentiableOn_extChartAt_symm (I := I) (x := x₀)).mdifferentiableAt
        ((isOpen_extChartAt_target_of_boundaryless x₀).mem_nhds hy)
    have h6 : MDifferentiableAt 𝓘(ℝ, P) 𝓘(ℝ, E) (φ ∘ q) p :=
      ((contMDiffAt_extChartAt' (n := ∞) (by rwa [← extChartAt_source I])).comp p
        hqp).mdifferentiableAt (by simp)
    let D : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) I φ.symm (φ (q p))
    have h7 : (mfderiv 𝓘(ℝ, P) I q p : P →L[ℝ] E) = D ∘L fderiv ℝ (φ ∘ q) p := by
      have h8 := h4.mfderiv_eq (I := 𝓘(ℝ, P)) (I' := I)
      exact h8.trans ((mfderiv_comp p h5 h6).trans (by rw [mfderiv_eq_fderiv]; rfl))
    have h9 (i : Fin n) : D (chartVectorField (T.gauge κ i) x₀ (φ (q p))) =
        T.gauge κ i (q p) := by
      refine (mfderiv_extChartAt_symm_chartVectorField (T.gauge κ i) x₀ hy).trans ?_
      rw [hleft]
    refine (congrArg (fun A : P →L[ℝ] E => A v) h7).trans ?_
    refine (congrArg D (h2.symm.trans (hL _ _))).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg _ (h9 i))
  refine ⟨fun j => ∑ i, G p v i * T.turn κ (q p) i j, h3.trans ?_, fun j => ?_⟩
  · simp only [MetricFrame.gauge, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ ((‖G p₀‖ + 1) * ‖v‖) fun i _ => ?_).trans_eq
      (by simp [mul_assoc])
    rw [abs_mul]
    have h4 : |T.turn κ (q p) i j| ≤ 1 :=
      entry_norm_bound_of_unitary (Matrix.mem_specialOrthogonalGroup_iff.1 (T.turn_mem κ _)).1 i j
    refine (mul_le_of_le_one_right (abs_nonneg _) h4).trans ((norm_le_pi_norm (G p v) i).trans ?_)
    exact ((G p).le_opNorm v).trans (mul_le_mul_of_nonneg_right hp.le (norm_nonneg _))

/-- **The differential of a smooth map in the frame** is bounded on compact sets. -/
theorem exists_mfderiv_eq_sum [BoundarylessManifold I N] (T : MetricFrame I N n) {q : P → N}
    (hq : ContMDiff 𝓘(ℝ, P) I ∞ q) {L : Set P} (hL : IsCompact L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ L, ∀ v : P, ∃ c : Fin n → ℝ,
      mfderiv 𝓘(ℝ, P) I q p v = ∑ i, c i • T.frame i (q p) ∧ ∀ i, |c i| ≤ C * ‖v‖ := by
  refine hL.induction_on (p := fun L => ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ L, ∀ v : P, ∃ c : Fin n → ℝ,
      mfderiv 𝓘(ℝ, P) I q p v = ∑ i, c i • T.frame i (q p) ∧ ∀ i, |c i| ≤ C * ‖v‖)
    ⟨0, le_rfl, by simp⟩ (fun L L' hLL' ⟨C, h0, hC⟩ => ⟨C, h0, fun p hp => hC p (hLL' hp)⟩)
    (fun L L' ⟨C, h0, hC⟩ ⟨C', h0', hC'⟩ => ⟨C + C', add_nonneg h0 h0', fun p hp v => ?_⟩)
    fun p _ => ?_
  · rcases hp with hp | hp
    · obtain ⟨c, hc, hcC⟩ := hC p hp v
      exact ⟨c, hc, fun i => (hcC i).trans (by gcongr; exact le_add_of_nonneg_right h0')⟩
    · obtain ⟨c, hc, hcC⟩ := hC' p hp v
      exact ⟨c, hc, fun i => (hcC i).trans (by gcongr; exact le_add_of_nonneg_left h0)⟩
  · obtain ⟨C, hC⟩ := exists_mfderiv_eq_sum_nhds T (.of_forall fun p => hq.contMDiffAt (x := p))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hC, |C|, abs_nonneg C, fun p hp v => ?_⟩
    obtain ⟨c, hc, hcC⟩ := hp v
    exact ⟨c, hc, fun i => (hcC i).trans (by gcongr; exact le_abs_self C)⟩

end FurtherProofs.InstantonKnot
