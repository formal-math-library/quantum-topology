/-
Patches of families of connections whose energy tends to zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.PointPatch

/-!
# Patches of nearly flat connections

Where the energy of a family of connections tends to zero and the self-dual curvature stays bounded,
there are gauges in which the forms tend to zero.

## Main results

* `FurtherProofs.PropertyP.exists_isPatch_of_tendsto_energy`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}
  {κ : Type*} {l : Filter κ} [l.NeBot] {A : κ → Fin 4 → M → ℍ[ℝ]} {x : M}

/-- **Patches where the energy tends to zero.**  In their gauges the forms tend to zero. -/
theorem exists_isPatch_of_tendsto_energy (ht : IsTwist e q) (hA : ∀ n, IsConnection I q (A n))
    {O : Set M} (hO : O ∈ 𝓝 x) (hE : Tendsto (fun n =>
      ∫⁻ y in O, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e) l (𝓝 0)) {Λ : ℝ}
    (hF : ∀ᶠ n in l, ∀ y ∈ O, ∀ i, ‖selfDualCurvature he (A n) i y‖ ≤ Λ) :
    ∃ (F : κ → M → ℍ[ℝ]) (U : Set M), x ∈ U ∧ IsPatch he q l A F U ∅ ⊤ ∧
      ∀ k ∈ ({2, 4} : Set ℝ≥0∞), Tendsto (fun n =>
        eLpNorm (toForm (gaugeTransform e (F n) (A n))) k ((frameVolume e).restrict U)) l
          (𝓝 0) := by
  obtain ⟨θ₀, ε₀, C, hθ₀, hθ₀', hε₀, hC, hgauge⟩ := exists_chart_gauge he one_half_pos
  obtain ⟨S, hS, hSle⟩ := exists_eLpNorm_half_ball_le FormSpace
  obtain ⟨V, hVO, hVo, hxV, hV⟩ := exists_disjoint_translates ht hO
  obtain ⟨p, r, R₀, hp, hpx, hpV⟩ := exists_isFrameChart he x (hVo.mem_nhds hxV) hθ₀
  set R := min (R₀ / 2) 1
  have hR0 : 0 < R := lt_min (half_pos hp.pos) one_pos
  have hR1 : R ≤ 1 := min_le_right _ _
  have hRR : R < R₀ := (min_le_left _ _).trans_lt (half_lt_self hp.pos)
  have hbR : closedBall (0 : E₄) R ⊆ ball 0 R₀ := closedBall_subset_ball hRR
  have hbV : ∀ y ∈ closedBall (0 : E₄) R, p y ∈ V := fun y hy => hpV (mem_image_of_mem p (hbR hy))
  obtain ⟨K, hK, hK'⟩ := hgauge p r R₀ R Λ hp hR0 hRR
  set ε : κ → ℝ≥0∞ := fun n =>
    ∫⁻ y in O, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e
  set a : (E₄ → ℍ[ℝ]) → κ → E₄ → FormSpace := fun u n y =>
    components (gaugeForm u (formPullback he p (A n)) y)
  -- the gauges
  have h1 : ∀ᶠ n in l, ∃ u : E₄ → ℍ[ℝ], (ContDiff ℝ ∞ u ∧ ∀ x, ‖u x‖ = 1) ∧
      ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖a u n x‖ ^ 2 + gradSq (a u n) x) ≤ C * (ε n).toReal ∧
        IsMorreyGauge (formPullback he p (A n)) (ball 0 (R / 2)) K u := by
    filter_upwards [hE.eventually_lt_const (ENNReal.ofReal_pos.2 hε₀), hF] with n hn hn'
    obtain ⟨u, hu, hu1, h2, h3⟩ := hK' (A n) (fun i => (hA n i).1) (fun i => (hA n i).2.1)
      (ε n).toReal ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal hε₀.le hn.le⟩
        ((lintegral_mono_set (by
          rintro _ ⟨y, hy, rfl⟩
          exact hVO (hbV y (ball_subset_closedBall hy)))).trans_eq
            (ENNReal.ofReal_toReal hn.ne_top).symm)
    have h4 : 2 * (1 / 2 : ℝ) * R = R := by ring
    rw [h4] at h3
    obtain ⟨h5, -⟩ := h3 0 le_rfl fun y hy i => hn' _ (hVO (hbV y (ball_subset_closedBall hy))) i
    exact ⟨u, ⟨hu, hu1⟩, h2, by rwa [one_div_mul_eq_div] at h5⟩
  obtain ⟨u, hu⟩ := h1.choice
  have hR2 : 0 < R / 2 := half_pos hR0
  have hb2 : ball (0 : E₄) (R / 2) ⊆ closedBall 0 R :=
    (ball_subset_ball (half_le_self hR0.le)).trans ball_subset_closedBall
  obtain ⟨F, hFle, hFp⟩ := hp.exists_isPatch (l := l) (hθ₀'.trans (by norm_num)) ht hA hR2
    ((half_lt_self hR0).trans hRR) (fun g y hy hgy => hV g y
      (hpV (image_mono (hb2.trans hbR) hy)) (hpV (image_mono (hb2.trans hbR) hgy)))
    (hu.mono fun n hn => hn.1) (Z₀ := ∅) fun y hy => ⟨R / 2 - ‖y‖, K, by simpa using hy.1, hK,
      hu.mono fun n hn => hn.2.2.mono (ball_subset_ball' (by simp))⟩
  refine ⟨F, ⋃ g : G, (fun x => g • x) '' (p '' ball 0 (R / 2)),
    mem_iUnion.2 ⟨1, x, ⟨0, mem_ball_self hR2, hpx⟩, one_smul G x⟩,
    (hFp ⊤ ⟨univ, univ_mem, fun _ _ _ _ _ _ => le_top⟩).mono (by simp) le_top, fun k hk => ?_⟩
  have h2 : Tendsto (fun n => (Fintype.card G : ℝ≥0∞) *
      (4 * ENNReal.ofReal (√(S * (C * (ε n).toReal))))) l (𝓝 0) := by
    have h3 : Tendsto (fun n => √(S * (C * (ε n).toReal))) l (𝓝 0) := by
      have h4 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hE
      simpa using (((h4.const_mul C).const_mul S).sqrt)
    have h5 := ENNReal.Tendsto.const_mul (a := (Fintype.card G : ℝ≥0∞))
      (ENNReal.Tendsto.const_mul (a := 4) (ENNReal.tendsto_ofReal h3) (.inr (by simp)))
        (.inr (by simp))
    simpa using h5
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hFle, hu] with n hn hun
  refine (hn k hk).trans ?_
  have h3 := hp.contDiffOn_components hRR (fun i => (hA n i).1) hun.1.1 hun.1.2
  gcongr
  exact hSle (a (u n) n) R _ hR0 hR1 (h3.mono ball_subset_closedBall)
    (((h3.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall) (integrableOn_gradSq hR0 (h3.of_le (by simp))) hun.2.1 k hk

end FurtherProofs.PropertyP
