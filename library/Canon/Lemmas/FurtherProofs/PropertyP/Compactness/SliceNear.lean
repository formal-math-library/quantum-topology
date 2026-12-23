/-
Transforms of a solution in the slices through nearby connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Limit
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.NearGap

/-!
# Slices through connections near a solution

Let `B` be a bounded solution of the perturbed equation of anti-self-duality whose covariant
derivative bounds twisted functions.  Every approximate solution `A` which is close to `B` in `L²`
and in `L⁴` is close to a transform of `B` in the slice through `A`.

## Main results

* `FurtherProofs.PropertyP.exists_gaugeTransform_eq_add`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {B : Fin 4 → M → ℍ[ℝ]}

/-- **Approximate solutions near a solution** `B` are close to a transform of `B` in their slice. -/
theorem exists_gaugeTransform_eq_add (hE : finrank ℝ E = 4) (ht : IsTwist e q) {χ : ℕ → M → ℝ}
    (hχ : IsSlowCutoff e G χ) {τ : M → ℝ} (hτ : IsExhaustion e τ) {N₀ : ℝ}
    (hB : IsSolution he P B) (hN₀ : ∀ x i j k, |structureFunction he i j k x| ≤ N₀) {S : ℝ≥0}
    (hS : IsSobolevPiece I e univ S) (hR : ∃ R : ℝ, ∀ i x, ‖B i x‖ ≤ R) {C₀ : ℝ≥0}
    (hgap : HasGap (I := I) e q B C₀) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ (A : Fin 4 → M → ℍ[ℝ]) (K : Set M), IsConnection I q A →
      Integrable (energyDensity he A) (frameVolume e) →
      (∃ L : ℝ, ∀ i x, ‖selfDualCurvature he A i x‖ ≤ L) →
      (∀ p ∈ ({2, 12 / 5} : Set ℝ≥0∞),
        eLpNorm (selfDualForm (selfDualCurvature he A + P.toFun A)) p (frameVolume e) ≤ ε) →
      IsClose e K A B ε →
      ∃ v ∈ gaugeGroup I q, ∃ w : M → FormSpace, ContMDiff I 𝓘(ℝ, FormSpace) ∞ w ∧
        IsConnection I q (components w) ∧ sliceEquation he P A w = 0 ∧
        gaugeTransform e v B = A + components w ∧
        eLpNorm w 2 (frameVolume e) ≤ δ ∧ eLpNorm w 4 (frameVolume e) ≤ δ := by
  set μ := frameVolume e
  by_contra! hcon
  have hpos : ∀ n : ℕ, 0 < ((n : ℝ≥0) + 1)⁻¹ := fun n => by positivity
  choose A K hA hint hL herr hclose hbad using fun n : ℕ => hcon _ (hpos n)
  -- the sequence `B, A 0, A 1, ..` converges to `B`
  set A' : ℕ → Fin 4 → M → ℍ[ℝ] := fun n => Nat.casesOn n B A
  have hA' : ∀ n, IsConnection I q (A' n) := fun n => by
    cases n
    exacts [hB.isConnection, hA _]
  obtain ⟨R, hR⟩ := hR
  have hbdd : ∀ n, ∃ R' : ℝ, ∀ i x, ‖A' n i x‖ ≤ R' := fun n => by
    cases n with
    | zero => exact ⟨R, hR⟩
    | succ n =>
      obtain ⟨D, hD⟩ := (hclose n).exists_norm_le
      refine ⟨D + R, fun i x => ?_⟩
      have h1 : ‖A n i x - B i x‖ ≤ D := (PiLp.norm_apply_le (toForm (A n - B) x) i).trans (hD x)
      have h2 := norm_add_le_of_le h1 (hR i x)
      rwa [sub_add_cancel] at h2
  have hm : ∀ n, MemLp (deformationPotential he (A' n)) ∞ μ := fun n => by
    obtain ⟨R', hR'⟩ := hbdd n
    exact memLp_top_deformationPotential (fun i => (hA' n i).1.continuous) hN₀ hR'
  have hlim0 : Tendsto (fun n : ℕ => ((n : ℝ≥0) + 1)⁻¹) atTop (𝓝 0) := by
    refine NNReal.tendsto_coe.1 (tendsto_one_div_add_atTop_nhds_zero_nat.congr fun n => ?_)
    simp
  have hlim : Tendsto (fun n => eLpNorm (toForm (A' n - A' 0) - 0) 4 μ) atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_coe.2 hlim0) (fun _ => zero_le) fun n => ?_
    rw [sub_zero]
    exact (hclose n).eLpNorm_le 4 (by simp)
  obtain ⟨K₁, hK₁⟩ := exists_eLpNorm_four_le_of_tendsto ht hτ hN₀ (hτ.isEmbedded he hS q) hA' hm
    MemLp.zero hlim
  -- the radius in `L⁴`
  set δ₁ := min δ (1 / (4 * (K₁ + 1)))
  have hδ₁ : 0 < δ₁ := lt_min hδ (by positivity)
  have hδK : K₁ * (2 * δ₁ ^ 2) < δ₁ := by
    have h1 : δ₁ ≤ 1 / (4 * (K₁ + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity), ← NNReal.coe_le_coe] at h1
    rw [← NNReal.coe_pos] at hδ₁
    rw [← NNReal.coe_lt_coe]
    push_cast at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 hδ₁.le, mul_pos hδ₁ hδ₁]
  have hf : Continuous fun θ : ℝ≥0 => K₁ * (θ + (4 * P.majorant.bound + 2 * (P.bound * (2 * C₀) +
      (S + 1) ^ 2 * (2 * C₀ + 3) * θ) + 1) * θ + 2 * δ₁ ^ 2 +
        2 * (2 * ((S + 1) ^ 2 * (2 * C₀ + 3) * θ)) * δ₁) := by fun_prop
  have hg : Tendsto (fun θ : ℝ≥0 => 4 * (θ * ((S + 1) * (C₀ ^ 2 + 1)))) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨n, hn, h1, h2, h3⟩ := (((tendsto_add_atTop_nat 1).eventually hK₁).and
    ((((hf.tendsto 0).comp hlim0).eventually (gt_mem_nhds (by simpa using hδK))).and
      (((hg.comp hlim0).eventually (ge_mem_nhds one_pos)).and
        (hlim0.eventually (ge_mem_nhds hδ₁))))).exists
  have hclose' := (hclose n).symm
  obtain ⟨L, hL⟩ := hL n
  obtain ⟨R', hR'⟩ := hbdd (n + 1)
  obtain ⟨w, u, hwc, hwI, hws, -, hu, hw2, hw4⟩ :=
    exists_isSolution_add hE ht hχ hτ hN₀ hS (hA n) hR' (hint n) (hm (n + 1))
      (hgap.of_near he hS hB.isConnection (hA n) ((hclose n).eLpNorm_le 4 (by simp)) h2) hL hn
      (herr n) h1 hB.isLimitSolution (isWeakTransform_toForm he hB.isConnection (hA n)
        ((hclose'.eLpNorm_le 2 (by simp)).trans_lt ENNReal.coe_lt_top))
      (hclose'.eLpNorm_le 2 (by simp))
      ((hclose'.eLpNorm_le 4 (by simp)).trans (ENNReal.coe_le_coe.2 h3))
  obtain ⟨v, hv, -, hvB⟩ := hu.exists_mem_gaugeGroup ht (fun i => (hB.isConnection i).1)
    fun i => ((hA n).add hwI i).1
  have h4 : δ₁ ≤ δ := min_le_left _ _
  exact (hbad n v hv w hwc hwI hws hvB (hw2.trans (ENNReal.coe_le_coe.2 (h3.trans h4)))).not_ge
    (hw4.trans (ENNReal.coe_le_coe.2 h4))

end FurtherProofs.PropertyP
