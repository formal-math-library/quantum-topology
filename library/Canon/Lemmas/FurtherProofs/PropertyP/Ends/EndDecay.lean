/-
Anti-self-dual connections of small energy decay exponentially on torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TorusDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TorusTime
import Mathlib.Algebra.Order.Field.Pi

/-!
# Exponential decay on torus ends

On the torus ends of a framed four-manifold the curvature of an anti-self-dual connection of small
energy decays exponentially.  The constants only depend on the ends.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.exists_energyDensity_coord_le`: on one end.
* `FurtherProofs.PropertyP.IsTorusTime.exists_energyDensity_le`: between two times.
* `FurtherProofs.PropertyP.IsTorusTime.exists_energyDensity_le_exp`: after a time.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Metric Manifold MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [Finite κ]

namespace IsTorusTime

/-- The energy in the unit balls of the coordinates. -/
theorem exists_integral_ball_le (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ) (k : κ) :
    ∃ N > 0, ∀ A : Fin 4 → M → ℍ[ℝ], IsConnection I q A → ∀ x : Space 4, 1 < x 0 →
      ∫ y in ball x 1, covNormSq quaternionBracket ((Φ k).form he A) 0 y ≤
        N * ∫ m in {m | τ m ∈ Icc (x 0 - 1) (x 0 + 1)}, energyDensity he A m ∂frameVolume e := by
  obtain ⟨N, hN⟩ := (Φ k).exists_lintegral_ball_le he
  refine ⟨2 * (N + 1), by positivity, fun A hA x hx => ?_⟩
  have hfin := isLocallyFiniteMeasure_frameVolume he
  set Z : Set M := {m | τ m ∈ Icc (x 0 - 1) (x 0 + 1)} with hZ
  have hZc : IsClosed Z := isClosed_Icc.preimage h.contMDiff.continuous
  have hZk : IsCompact Z := h.isCompact_preimage isCompact_Icc fun t ht => by
    show 0 < t
    linarith [ht.1]
  have hcont := hA.continuous_energyDensity (he := he)
  have hint : IntegrableOn (energyDensity he A) Z (frameVolume e) :=
    hcont.continuousOn.integrableOn_compact hZk
  have hball : ∀ y ∈ ball x 1, y 0 ∈ Ioo (x 0 - 1) (x 0 + 1) := fun y hy => by
    have h1 := (PiLp.norm_apply_le (y - x) 0).trans_lt (by simpa [dist_eq_norm] using hy)
    rw [PiLp.sub_apply, Real.norm_eq_abs, abs_lt] at h1
    constructor <;> linarith
  have hball0 : ∀ y ∈ ball x 1, 0 < y 0 := fun y hy => by linarith [(hball y hy).1]
  have h1 : ∫ y in ball x 1, covNormSq quaternionBracket ((Φ k).form he A) 0 y =
      2 * ∫ y in ball x 1, energyDensity he A ((Φ k).coord y) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_ball fun y hy =>
      (Φ k).covNormSq_form (fun i => (hA i).1) (hball0 y hy)
  have hm : AEStronglyMeasurable (fun y => energyDensity he A ((Φ k).coord y))
      (volume.restrict (ball x 1)) :=
    (hcont.comp_continuousOn ((Φ k).contMDiffOn_coord.continuousOn.mono
      hball0)).aestronglyMeasurable measurableSet_ball
  have h2 : ∫ y in ball x 1, energyDensity he A ((Φ k).coord y) ≤
      N * ∫ m in Z, energyDensity he A m ∂frameVolume e := by
    have h0 : 0 ≤ ∫ m in Z, energyDensity he A m ∂frameVolume e :=
      integral_nonneg fun m => energyDensity_nonneg he A m
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y => energyDensity_nonneg he A _) hm]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    have h3 := hN (Z.indicator fun m => ENNReal.ofReal (energyDensity he A m))
      (hcont.measurable.ennreal_ofReal.indicator hZc.measurableSet) x hx.le
    rw [lintegral_indicator hZc.measurableSet, ← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun m => energyDensity_nonneg he A m)] at h3
    rw [ENNReal.ofReal_mul N.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    refine le_trans (setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun y hy => ?_)) h3
    rw [indicator_of_mem]
    show τ _ ∈ Icc _ _
    rw [h.apply_coord k (hball0 y hy)]
    exact Ioo_subset_Icc_self (hball y hy)
  have h0 : 0 ≤ ∫ m in Z, energyDensity he A m ∂frameVolume e :=
    integral_nonneg fun m => energyDensity_nonneg he A m
  rw [h1]
  nlinarith

/-- **Exponential decay on one end.** -/
theorem exists_energyDensity_coord_le (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hq : HasNoInvariants q) {δ : ℝ} (hδ : 0 < δ) (k : κ) :
    ∃ ε > 0, ∃ r > 0, ∃ C, ∀ (A : Fin 4 → M → ℍ[ℝ]) (t₀ t₁ : ℝ), IsConnection I q A → 4 < t₀ →
      (∀ x, τ x ∈ Icc (t₀ - 4) (t₁ + 4) → ∀ i, selfDualCurvature he A i x = 0) →
      (∀ t ∈ Icc (t₀ - 2) (t₁ + 2), ∫ x in {x | τ x ∈ Icc (t - 1) (t + 1)},
        energyDensity he A x ∂frameVolume e ≤ ε) →
      ∀ y : Space 4, y 0 ∈ Icc t₀ t₁ → √(energyDensity he A ((Φ k).coord y)) ≤ δ ∧
        √(energyDensity he A ((Φ k).coord y)) ≤
          C * (Real.exp (-r * (y 0 - t₀)) + Real.exp (-r * (t₁ - y 0))) := by
  obtain ⟨g, g', hg⟩ := (Φ k).exists_anticommute ht hq
  have hs : ∀ j, (![(Φ k).step g, (Φ k).step g'] : Fin 2 → Space 4) j ≠ 0 := fun j => by
    fin_cases j
    · exact (Φ k).step_ne_zero ht hg
    · exact (Φ k).step_ne_zero (h := g) ht (by rw [hg, neg_neg])
  obtain ⟨ε, hε, r, hr, C, hC⟩ := exists_curvature_decay (Φ k).length_pos hs hδ
  obtain ⟨N, hN0, hN⟩ := h.exists_integral_ball_le (q := q) he k
  refine ⟨ε / N, by positivity, r, hr, C, fun A t₀ t₁ hA ht₀ h0 hε' y hy => ?_⟩
  have hJ : Icc (t₀ - 4) (t₁ + 4) ⊆ Ioi 0 := fun t ht => by
    show 0 < t
    linarith [ht.1]
  have hinst := (Φ k).isTorusInstanton_form (he := he) ht hA hJ hg fun z hz =>
    h0 _ (by rwa [h.apply_coord k (hJ hz)])
  have h1 := hC _ _ _ t₀ t₁ hinst subset_rfl (fun x hx => ?_) y hy
  · have hy0 : 0 < y 0 := by linarith [hy.1]
    have h2 : √(energyDensity he A ((Φ k).coord y)) ≤
        √(covNormSq quaternionBracket ((Φ k).form he A) 0 y) := by
      refine Real.sqrt_le_sqrt ?_
      rw [(Φ k).covNormSq_form (fun i => (hA i).1) hy0]
      linarith [energyDensity_nonneg he A ((Φ k).coord y)]
    exact ⟨h2.trans h1.1, h2.trans h1.2⟩
  · refine (hN A hA x (by linarith [hx.1])).trans ?_
    have h3 := hε' (x 0) hx
    rw [le_div_iff₀ hN0] at h3
    linarith

/-- **Exponential decay on the torus ends**, between two times. -/
theorem exists_energyDensity_le (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hq : HasNoInvariants q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∃ r > 0, ∃ C, ∀ (A : Fin 4 → M → ℍ[ℝ]) (t₀ t₁ : ℝ), IsConnection I q A → 4 < t₀ →
      (∀ x, τ x ∈ Icc (t₀ - 4) (t₁ + 4) → ∀ i, selfDualCurvature he A i x = 0) →
      (∀ t ∈ Icc (t₀ - 2) (t₁ + 2), ∫ x in {x | τ x ∈ Icc (t - 1) (t + 1)},
        energyDensity he A x ∂frameVolume e ≤ ε) →
      ∀ x, τ x ∈ Icc t₀ t₁ → √(energyDensity he A x) ≤ δ ∧ √(energyDensity he A x) ≤
        C * (Real.exp (-r * (τ x - t₀)) + Real.exp (-r * (t₁ - τ x))) := by
  cases nonempty_fintype κ
  choose ε hε r hr C hC using fun k => h.exists_energyDensity_coord_le he ht hq hδ k
  obtain ⟨ε', hε', hεk⟩ := Pi.exists_forall_pos_add_lt hε
  obtain ⟨r', hr', hrk⟩ := Pi.exists_forall_pos_add_lt hr
  refine ⟨ε', hε', r', hr', ∑ k, |C k|, fun A t₀ t₁ hA ht₀ h0 hen x hx => ?_⟩
  obtain ⟨k, y, hy, rfl⟩ := h.exists_coord_eq (x := x) (by linarith [hx.1])
  rw [← hy] at hx ⊢
  have h1 := hC k A t₀ t₁ hA ht₀ h0 (fun t ht => (hen t ht).trans (by
    have := hεk k
    linarith)) y hx
  refine ⟨h1.1, h1.2.trans ?_⟩
  have h2 : C k ≤ ∑ k, |C k| := (le_abs_self _).trans
    (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  have h3 : r' ≤ r k := by
    have := hrk k
    linarith
  have h4 : 0 ≤ ∑ k, |C k| := by positivity
  have h5 : 0 ≤ y 0 - t₀ := sub_nonneg.2 hx.1
  have h6 : 0 ≤ t₁ - y 0 := sub_nonneg.2 hx.2
  gcongr

/-- **Exponential decay on the torus ends**, after a time. -/
theorem exists_energyDensity_le_exp (h : IsTorusTime τ Φ) (he : IsLocalFrameOn I E ∞ e univ)
    (ht : IsTwist e q) (hq : HasNoInvariants q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∃ r > 0, ∃ C, ∀ (A : Fin 4 → M → ℍ[ℝ]) (t₀ : ℝ), IsConnection I q A → 4 < t₀ →
      (∀ x, t₀ - 4 ≤ τ x → ∀ i, selfDualCurvature he A i x = 0) →
      (∀ t, t₀ - 2 ≤ t → ∫ x in {x | τ x ∈ Icc (t - 1) (t + 1)},
        energyDensity he A x ∂frameVolume e ≤ ε) →
      ∀ x, t₀ ≤ τ x → √(energyDensity he A x) ≤ δ ∧ √(energyDensity he A x) ≤
        C * Real.exp (-r * (τ x - t₀)) := by
  obtain ⟨ε, hε, r, hr, C, hC⟩ := h.exists_energyDensity_le he ht hq hδ
  refine ⟨ε, hε, r, hr, C, fun A t₀ hA ht₀ h0 hen x hx => ?_⟩
  have h1 : ∀ t₁, τ x ≤ t₁ → √(energyDensity he A x) ≤ δ ∧ √(energyDensity he A x) ≤
      C * (Real.exp (-r * (τ x - t₀)) + Real.exp (-r * (t₁ - τ x))) := fun t₁ ht₁ =>
    hC A t₀ t₁ hA ht₀ (fun y hy => h0 y hy.1) (fun t ht => hen t ht.1) x ⟨hx, ht₁⟩
  refine ⟨(h1 _ le_rfl).1, ?_⟩
  have h2 : Filter.Tendsto (fun t₁ : ℝ => C * (Real.exp (-r * (τ x - t₀)) +
      Real.exp (-r * (t₁ - τ x)))) Filter.atTop (𝓝 (C * (Real.exp (-r * (τ x - t₀)) + 0))) := by
    refine ((Real.tendsto_exp_atBot.comp ?_).const_add _).const_mul _
    exact (Filter.tendsto_atTop_add_const_right _ _ Filter.tendsto_id).const_mul_atTop_of_neg
      (neg_lt_zero.2 hr)
  rw [add_zero] at h2
  exact ge_of_tendsto h2 (Filter.eventually_ge_atTop (τ x) |>.mono fun t₁ ht₁ => (h1 t₁ ht₁).2)

end IsTorusTime

end FurtherProofs.PropertyP
