/-
Connections with small curvature on a shell about a circle are extended over the tube.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Replace
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Core
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.JoinedTube

/-!
# Filling of tubes about circles

A connection whose curvature is small on a shell about the axis of a flat tube can be changed inside
the shell so that its curvature is as small there, unless its charge in the tube is large.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.exists_filling`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Metric
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Image

variable {T : MetricFrame I M 4} {ℓ c ρ r : ℝ}

theorem isOpen_image_ball [CompleteSpace E] (U : FlatTube T ℓ c (-1) ρ) (hc : c ≠ 0) (hr : r ≤ ρ) :
    IsOpen (U.map '' {v | v.2 ∈ ball 0 r}) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv' : v ∈ tubeDomain (-1) ρ :=
    ⟨neg_one_lt_zero.trans_le (norm_nonneg _), (mem_ball_zero_iff.1 hv).trans_le hr⟩
  rw [← U.map_nhds hc hv']
  exact image_mem_map ((isOpen_ball.preimage continuous_snd).mem_nhds hv)

theorem isPreconnected_image_ball (U : FlatTube T ℓ c (-1) ρ) (hr : r ≤ ρ) :
    IsPreconnected (U.map '' {v | v.2 ∈ ball 0 r}) := by
  refine (((convex_ball (0 : EuclideanSpace ℝ (Fin 3)) r).linear_preimage
    (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))).isPreconnected).image _
      (U.contMDiffOn_map.continuousOn.mono fun v hv => ?_)
  exact ⟨neg_one_lt_zero.trans_le (norm_nonneg _), (mem_ball_zero_iff.1 hv).trans_le hr⟩

end Image

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [T2Space M]
  [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

variable (I M) in
/-- **Filling of a tube.**  A connection with small curvature on a shell and small charge in the
    tube
is changed in the tube so that its energy there is small. -/
theorem exists_filling : ∃ δ > 0, ∃ C : ℝ, ∀ {T : MetricFrame I M 4} {ℓ c ρ r : ℝ}
    (U : FlatTube T ℓ c (-1) ρ) (F : QuaternionBundle T) {A : M → FormSpace} {φ : ℝ → ℝ},
    0 < ℓ → 0 < c → 0 < r → 16 * r ≤ ρ → F.IsConnection A → U.IsShellBound F A r φ →
    (∀ s, φ s ≤ δ) → r⁻¹ * ∫ s in (0 : ℝ)..ℓ, φ s ^ 2 ≤ δ →
    |∫ x in U.core (8 * r), F.chargeDensity A x ∂T.volume| ≤ Real.pi ^ 2 →
    ∃ B, F.IsConnection B ∧ (∀ x ∉ U.core (8 * r), B x = A x) ∧
      ∫ x in U.core (8 * r), F.energyDensity B x ∂T.volume ≤
        C * (r⁻¹ * ∫ s in (0 : ℝ)..ℓ, φ s ^ 2) := by
  obtain ⟨δ, hδ, K, hK, hjoined⟩ := exists_joined I M
  set V := volume.real (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 8) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨min δ (1 / ((K + 8) * V + 1)), by positivity, (K + 8) * V,
    fun {T ℓ c ρ r} U F {A φ} hℓ hc hr hrρ hA hφ hφδ hφi hq => ?_⟩
  set ε := r⁻¹ * ∫ s in (0 : ℝ)..ℓ, φ s ^ 2 with hε
  obtain ⟨B, w, hB, hw, hjoin, hBe⟩ := hjoined U F hℓ hc hr hrρ hA hφ fun s =>
    (hφδ s).trans (min_le_left _ _)
  have hdom {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : p ∈ tubeDomain (6 * r) (15 / 2 * r)) :
      p ∈ tubeDomain (-1) ρ :=
    ⟨by linarith [hp.1], by linarith [hp.2]⟩
  set O := U.map '' {v | v.2 ∈ ball 0 (7 * r)} with hO
  have hOo : IsOpen O := U.isOpen_image_ball hc.ne' (by linarith)
  have hOc : IsPreconnected O := U.isPreconnected_image_ball (by linarith)
  have hL : IsCompact (U.core (13 / 2 * r)) := U.isCompact_core hℓ (by norm_num) (by linarith)
  have hLO : U.core (13 / 2 * r) ⊆ O := image_mono fun v hv =>
    mem_ball_zero_iff.2 (lt_of_le_of_lt hv (by linarith))
  have hO8 : O ⊆ U.core (8 * r) := image_mono fun v hv =>
    (mem_ball_zero_iff.1 hv).le.trans (by linarith)
  have hOL {x} (hx : x ∈ O) (hxL : x ∉ U.core (13 / 2 * r)) :
      ∃ p ∈ tubeDomain (6 * r) (15 / 2 * r), U.map p = x := by
    obtain ⟨p, hp, rfl⟩ := hx
    refine ⟨p, ⟨?_, (mem_ball_zero_iff.1 hp).trans (by linarith)⟩, rfl⟩
    by_contra! h
    exact hxL ⟨p, h.trans (by linarith), rfl⟩
  have hE : Module.finrank ℝ E = 4 := by
    let x₀ := U.map (0, 0)
    exact (Module.finrank_eq_card_basis ((T.isLocalFrameOn_gauge (T.index x₀)).toBasisAt
      (T.mem_source_index x₀))).trans (Fintype.card_fin 4)
  -- the charges
  have hint {A' : M → FormSpace} (hA' : F.IsConnection A') (s : Set M) :
      IntegrableOn (F.chargeDensity A') s T.volume ∧
        IntegrableOn (F.energyDensity A') s T.volume :=
    ⟨((QuaternionBundle.continuous_chargeDensity hA').integrable_of_hasCompactSupport
      (.of_compactSpace _)).integrableOn,
    ((QuaternionBundle.continuous_energyDensity hA').integrable_of_hasCompactSupport
      (.of_compactSpace _)).integrableOn⟩
  have hi : 0 ≤ ε := mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg hℓ.le fun s _ => sq_nonneg _)
  have hKV : (K + 8) * V * ε < 1 := by
    have h1 := mul_le_mul_of_nonneg_left (hφi.trans (min_le_right _ _))
      (mul_nonneg (by positivity : 0 ≤ K + 8) hV0)
    refine h1.trans_lt ?_
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have hslice {A' : M → FormSpace} (hA' : F.IsConnection A') {S : Set (EuclideanSpace ℝ (Fin 3))}
      (hS : MeasurableSet S)
      (hS8 : S ⊆ closedBall 0 (8 * r))
      (h : ∀ p, p.2 ∈ S → (c * r) ^ 4 * F.energyDensity A' (U.map p) ≤ (K + 8) * φ p.1 ^ 2) :
      ∫ x in U.map '' {v | v.2 ∈ S}, F.energyDensity A' x ∂T.volume ≤ (K + 8) * V * ε :=
    U.setIntegral_energyDensity_le hℓ hc hr hA' hS (fun y hy => by
      have := mem_closedBall_zero_iff.1 (hS8 hy)
      exact ⟨neg_one_lt_zero.trans_le (norm_nonneg _), by linarith⟩) hS8 hφ.continuous
      (by positivity) h
  have habs {A' : M → FormSpace} (hA' : F.IsConnection A') (s : Set M) :
      |∫ x in s, F.chargeDensity A' x ∂T.volume| ≤ ∫ x in s, F.energyDensity A' x ∂T.volume :=
    (abs_integral_le_integral_abs).trans (integral_mono (hint hA' s).1.abs (hint hA' s).2
      fun x => F.abs_chargeDensity_le A' x)
  have hBe' {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : ‖p.2‖ < 15 / 2 * r) :
      (c * r) ^ 4 * F.energyDensity B (U.map p) ≤ (K + 8) * φ p.1 ^ 2 :=
    (hBe p hp).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hAe {p : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : p ∈ tubeDomain r (16 * r)) :
      (c * r) ^ 4 * F.energyDensity A (U.map p) ≤ (K + 8) * φ p.1 ^ 2 :=
    (hφ.energyDensity_le hp).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hq' : |∫ x in O, (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume| <
      2 * Real.pi ^ 2 := by
    have h1 : |∫ x in O, F.chargeDensity B x ∂T.volume| ≤ (K + 8) * V * ε :=
      (habs hB O).trans (hslice hB measurableSet_ball (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))) fun p hp => hBe' (by
          linarith [mem_ball_zero_iff.1 hp]))
    have h2 : |∫ x in U.core (8 * r) \ O, F.chargeDensity A x ∂T.volume| ≤ (K + 8) * V * ε := by
      refine (habs hA _).trans ((setIntegral_mono_set (hint hA _).2
        (ae_of_all _ fun x => F.energyDensity_nonneg A x) (LE.le.eventuallyLE ?_)).trans
          (hslice hA (S := closedBall 0 (8 * r) \ ball 0 (7 * r))
            (measurableSet_closedBall.diff measurableSet_ball) sdiff_subset fun p hp => hAe ?_))
      · rintro _ ⟨⟨p, hp, rfl⟩, hpO⟩
        exact ⟨p, ⟨mem_closedBall_zero_iff.2 hp, fun h => hpO ⟨p, h, rfl⟩⟩, rfl⟩
      · have h5 := mem_closedBall_zero_iff.1 hp.1
        have h6 : 7 * r ≤ ‖p.2‖ := not_lt.1 fun h => hp.2 (mem_ball_zero_iff.2 h)
        exact ⟨by linarith, by linarith⟩
    have h3 := setIntegral_sdiff hOo.measurableSet (hint hA (U.core (8 * r))).1 hO8
    have h4 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [integral_sub (hint hB O).1 (hint hA O).1]
    have := abs_le.1 h1
    have := abs_le.1 h2
    have := abs_le.1 hq
    rw [abs_lt]
    constructor <;> linarith
  obtain ⟨D, hD, hDA, hDB⟩ := QuaternionBundle.exists_isConnection_eq_of_abs_lt hE hA hB hw hOo hOc
    hL hLO (fun x hx hxL => by
      obtain ⟨p, hp, rfl⟩ := hOL hx hxL
      exact norm_ne_zero_iff.1 (by simp [(hjoin p hp).1])) (fun x hx hxL => by
      obtain ⟨p, hp, rfl⟩ := hOL hx hxL
      rw [(hjoin p hp).2]
      refine QuaternionBundle.gaugeTransform_congr ?_
      rw [← U.map_nhds hc.ne' (hdom hp)]
      refine eventually_map.2 ?_
      filter_upwards [(isOpen_tubeDomain _ _).mem_nhds hp] with q hq
      rw [(hjoin q hq).1, inv_one, one_smul]) hq'
  refine ⟨D, hD, fun x hx => hDA x fun h => hx (hO8 h), ?_⟩
  have h8 : U.core (8 * r) = U.map '' {v | v.2 ∈ closedBall 0 (8 * r)} := by simp [core]
  rw [h8]
  refine hslice hD measurableSet_closedBall subset_rfl fun p hp => ?_
  by_cases hp7 : ‖p.2‖ < 7 * r
  · rw [hDB _ ⟨p, mem_ball_zero_iff.2 hp7, rfl⟩]
    exact hBe' (by linarith)
  · have hp8 := mem_closedBall_zero_iff.1 hp
    have hO7 : O ⊆ U.core (7 * r) := image_mono fun v hv => (mem_ball_zero_iff.1 hv).le
    have h9 {q : ℝ × EuclideanSpace ℝ (Fin 3)} (hq : 7 * r < ‖q.2‖) (hq' : ‖q.2‖ < 16 * r) :
        F.energyDensity D (U.map q) = F.energyDensity A (U.map q) := by
      have h10 : U.map q ∉ U.core (7 * r) := fun h => hq.not_ge ((U.map_mem_core_iff
        neg_one_lt_zero (by linarith) ⟨neg_one_lt_zero.trans_le (norm_nonneg _), by linarith⟩).1 h)
      have h11 : D =ᶠ[𝓝 (U.map q)] A := by
        filter_upwards [(U.isCompact_core hℓ neg_one_lt_zero
            (by linarith)).isClosed.isOpen_compl.mem_nhds
          h10] with x hx using hDA x fun h => hx (hO7 h)
      simp only [QuaternionBundle.energyDensity, QuaternionBundle.curvature_congr h11]
    have h10 : F.energyDensity D (U.map p) = F.energyDensity A (U.map p) := by
      have h11 : p ∈ tubeDomain (-1) ρ := ⟨neg_one_lt_zero.trans_le (norm_nonneg _), by linarith⟩
      have h12 : ContinuousAt (fun s : ℝ => U.map (p.1, s • p.2)) 1 := by
        refine ContinuousAt.comp (g := U.map) ?_ (by fun_prop)
        rw [one_smul]
        exact (U.contMDiffAt_map h11).continuousAt
      have h13 {f : M → ℝ} (hf : Continuous f) :
          Tendsto (fun s : ℝ => f (U.map (p.1, s • p.2))) (𝓝[>] 1) (𝓝 (f (U.map p))) := by
        have h := (hf.continuousAt.comp h12).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi (1 : ℝ)))
        simpa only [Function.comp_def, one_smul] using h
      refine tendsto_nhds_unique_of_eventuallyEq
        (h13 (QuaternionBundle.continuous_energyDensity hD))
        (h13 (QuaternionBundle.continuous_energyDensity hA)) ?_
      filter_upwards [Ioo_mem_nhdsGT (one_lt_two (α := ℝ))] with s hs
      have h14 : ‖s • p.2‖ = s * ‖p.2‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
      refine h9 ?_ ?_ <;> rw [h14] <;> nlinarith [hs.1, hs.2]
    rw [h10]
    exact hAe ⟨by linarith, by linarith⟩

end FurtherProofs.InstantonKnot.FlatTube
