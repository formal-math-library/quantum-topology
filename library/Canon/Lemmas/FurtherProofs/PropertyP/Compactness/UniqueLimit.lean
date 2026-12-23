/-
Limits of connections are unique modulo gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Cut
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Separation
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Limit

/-!
# Limits modulo gauge transformations

Connections which converge on the compact subsets of a manifold modulo twisted functions of norm one
have one limit modulo gauge transformations.

## Main result

* `FurtherProofs.PropertyP.ConvergesOn.isGaugeEquivalent`
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Limits are unique** modulo gauge transformations. -/
theorem ConvergesOn.isGaugeEquivalent {ν : Type*} {l : Filter ν} [l.NeBot]
    {A : ν → Fin 4 → M → ℍ[ℝ]} {B B' : Fin 4 → M → ℍ[ℝ]} (h : ConvergesOn e q l A B univ)
    (h' : ConvergesOn e q l A B' univ) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hB : IsConnection I q B) (hB' : IsConnection I q B') : IsGaugeEquivalent e q B B' := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  let K : CompactExhaustion M := default
  have key : ∀ n : ℕ, ∃ u : M → ℍ[ℝ], IsGaugeOn I q (K (n + 1)) u ∧ ∀ x ∈ K (n + 1), ∀ i,
      ‖gaugeTransform e u B i x - B' i x‖ ≤ 2 * (1 / ((n : ℝ) + 1)) := fun n => by
    have hε : 0 < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨m, ⟨f, hf, hfx⟩, f', hf', hfx'⟩ := ((h _ (subset_univ _) (K.isCompact (n + 1)) _
      hε).and (h' _ (subset_univ _) (K.isCompact (n + 1)) _ hε)).exists
    have hq := ht.ne_zero
    have h0 : ∀ x ∈ K (n + 1), f x ≠ 0 := fun x hx => norm_ne_zero_iff.1 (by simp [hfx x hx])
    have hu : ∀ x ∈ K (n + 1), ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (f⁻¹ * f') x := fun x hx =>
      contMDiffAt_mul (contMDiffAt_inv (hfx x hx).1 (h0 x hx)) (hfx' x hx).1
    have hu1 : ∀ x ∈ K (n + 1), ‖(f⁻¹ * f') x‖ = 1 := fun x hx => by
      simp [hfx x hx, hfx' x hx]
    refine ⟨f⁻¹ * f', fun x hx => ⟨(hu x hx).of_le (by simp), hu1 x hx, fun g _ => ?_⟩,
      fun x hx i => ?_⟩
    · simp only [Pi.mul_apply, Pi.inv_apply, hf g x, hf' g x, mul_inv_rev, inv_inv, mul_assoc,
        inv_mul_cancel_left₀ (hq g), inv_mul_cancel₀ (hq g), mul_one]
    · have h1 : f' =ᶠ[𝓝 x] f * (f⁻¹ * f') := by
        filter_upwards [(hfx x hx).1.continuousAt.eventually_ne (h0 x hx)] with y hy
        simp [mul_inv_cancel_left₀ hy]
      have h2 := gaugeTransform_mul_apply (e := e) ((hfx x hx).1.mdifferentiableAt (by simp))
        ((hu x hx).mdifferentiableAt (by simp)) (h0 x hx) (A m) i
      rw [← gaugeTransform_congr h1] at h2
      have h3 : ‖gaugeTransform e (f⁻¹ * f') B i x -
          gaugeTransform e (f⁻¹ * f') (gaugeTransform e f (A m)) i x‖ ≤ 1 / ((n : ℝ) + 1) := by
        refine le_of_eq_of_le ?_ ((hfx x hx).2.2 i)
        rw [norm_sub_rev (gaugeTransform e f (A m) i x), gaugeTransform, gaugeTransform,
          add_sub_add_right_eq_sub, ← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_inv, hu1 x hx,
          inv_one, one_mul, mul_one]
      have h4 := (hfx' x hx).2.2 i
      rw [h2] at h4
      calc _ ≤ _ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ _ := add_le_add h3 h4
        _ = _ := (two_mul _).symm
  choose u hu huB using key
  refine isGaugeEquivalent_of_tendsto he ht (fun i => (hB i).1) (fun i => (hB' i).1) K hu
    fun m => ?_
  have h1 : Tendsto (fun n : ℕ => 8 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).const_mul 8
  have h2 := ENNReal.Tendsto.const_mul (a := frameVolume e (K m) ^ (2 : ℝ≥0∞).toReal⁻¹)
    (ENNReal.tendsto_ofReal h1) (.inr (ENNReal.rpow_ne_top_of_nonneg (by positivity)
      (K.isCompact m).measure_ne_top))
  rw [ENNReal.ofReal_zero, mul_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  refine (eLpNorm_le_of_ae_bound (C := 8 * (1 / ((n : ℝ) + 1))) (ae_restrict_of_forall_mem
    (K.isCompact m).measurableSet fun x hx => ?_)).trans_eq (by rw [Measure.restrict_apply_univ])
  refine (norm_le_sum_norm _).trans ((Finset.sum_le_sum fun i _ => huB n x
    (K.subset (by omega) hx) i).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end FurtherProofs.PropertyP
