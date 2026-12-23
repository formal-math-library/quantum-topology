/-
The energy of a family of connections on small shells about a point where energy concentrates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.HoleGrowth

/-!
# The energy on shells about a bubble

Let the energy of a family of connections concentrate at a point and nowhere else near it, and let
the self-dual curvature be bounded away from this point.  On the shell of radius `s` about the point
the energy is in the limit at most a multiple of `s`.

## Main results

* `FurtherProofs.PropertyP.exists_shell_energy_le`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

namespace IsFrameChart

variable {p : E₄ → M} {r : M → E₄} {R θ : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The images of small balls are small. -/
theorem eventually_image_subset (h : IsFrameChart he p r R θ) {V : Set M} (hV : V ∈ 𝓝 (p 0)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), p '' ball 0 t ⊆ V := by
  obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 ((h.contMDiffOn.continuousOn.continuousAt
    (isOpen_ball.mem_nhds (mem_ball_self h.pos))).preimage_mem_nhds hV)
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  exact image_subset_iff.2 ((ball_subset_ball ht.2.le).trans hδV)

omit [FiniteDimensional ℝ E] in
/-- The images of balls are neighbourhoods. -/
theorem image_ball_mem_nhds (h : IsFrameChart he p r R θ) {t : ℝ} (ht : 0 < t) (htR : t ≤ R) :
    p '' ball 0 t ∈ 𝓝 (p 0) :=
  (h.mono ht htR).isOpen_image.mem_nhds (mem_image_of_mem p (mem_ball_self ht))

end IsFrameChart

variable [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **The energy on shells about a bubble.** -/
theorem exists_shell_energy_le (he : IsLocalFrameOn I E ∞ e univ) : ∃ θ₀ : ℝ, 0 < θ₀ ∧
    ∀ {κ : Type*} {l : Filter κ} {A : κ → Fin 4 → M → ℍ[ℝ]} {p : E₄ → M} {r : M → E₄} {R θ : ℝ},
      IsFrameChart he p r R θ → θ ≤ θ₀ → (∀ n, IsConnection I q (A n)) →
      (∃ Λ : ℝ, ∃ V ∈ 𝓝 (p 0), ∀ W ∈ 𝓝 (p 0), ∀ᶠ n in l, ∀ y ∈ V \ W, ∀ i,
        ‖selfDualCurvature he (A n) i y‖ ≤ Λ) →
      (∀ ε > 0, ∃ V ∈ 𝓝 (p 0), ∀ W ∈ 𝓝 (p 0), ∀ᶠ n in l,
        ∫⁻ y in V \ W, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤
          ENNReal.ofReal ε) →
      ∃ K s₀ : ℝ, 0 < s₀ ∧ ∀ s ∈ Ioo 0 s₀, ∀ᶠ n in l,
        ∫⁻ y in p '' (ball 0 s \ closedBall 0 (s / 10000)),
          ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal (K * s) := by
  obtain ⟨ε, C, hε, hC, hgrow⟩ := exists_lintegral_curvatureSq_hole_le
  refine ⟨min (1 / 256) (√ε / 471), by positivity, ?_⟩
  rintro κ l A p r R θ hp hθ hA ⟨Λ, V₁, hV₁, hΛ⟩ hconc
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans (hp.abs_sub_le 0 (mem_ball_self hp.pos) 0 0)
  have hθ1 : θ ≤ 1 / 256 := hθ.trans (min_le_left _ _)
  have hθ2 : (7 * 0) ^ 2 + (471 * θ) ^ 2 ≤ ε := by
    have h1 : 471 * θ ≤ √ε := by linarith [min_le_right (1 / 256) (√ε / 471)]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rwa [Real.sq_sqrt hε.le, ← zero_add ((471 * θ) ^ 2), ← zero_pow two_ne_zero,
      ← mul_zero (7 : ℝ)] at h2
  have hsmall {η : ℝ} (hη : 0 < η) : ∀ᶠ t in 𝓝[>] (0 : ℝ), (4 * Λ) ^ 2 * t ^ 4 ≤ η := by
    have h1 : Tendsto (fun t : ℝ => (4 * Λ) ^ 2 * t ^ 4) (𝓝[>] 0) (𝓝 ((4 * Λ) ^ 2 * 0 ^ 4)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    exact h1.eventually_le_const (by simpa using hη)
  have hmem {a b : ℝ} {V : Set M} (ha : a ≤ R) (hb : b ≤ R) (hV : p '' ball 0 b ⊆ V) :
      p '' {y | a < dist y 0 ∧ dist y 0 < b} ⊆ V \ p '' ball 0 a := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨hV (mem_image_of_mem p hy.2), fun ⟨z, hz, hzy⟩ => ?_⟩
    have h1 := hp.left_inv z (ball_subset_ball ha hz)
    rw [hzy, hp.left_inv y (ball_subset_ball hb hy.2)] at h1
    exact (h1 ▸ hz : y ∈ ball 0 a).not_gt hy.1
  have hmeas (a b : ℝ) : MeasurableSet {y : E₄ | a < dist y 0 ∧ dist y 0 < b} :=
    (measurableSet_lt measurable_const (measurable_id.dist measurable_const)).inter
      (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)
  -- the outer radius
  obtain ⟨V, hV, hVE⟩ := hconc (ε / 68) (by positivity)
  obtain ⟨R₁, ⟨hR₁, hR₁R⟩, hR₁V, hR₁Λ⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hp.pos)
    ((hp.eventually_image_subset (inter_mem hV₁ hV)).and (hsmall hε))).exists
  refine ⟨8 * (C * (2 * ε / R₁ + 2)), min R₁ ε, by positivity, fun s hs => ?_⟩
  have hs0 : 0 < s := hs.1
  have hsR₁ : s ≤ R₁ := hs.2.le.trans (min_le_left _ _)
  have hsε : s ≤ ε := hs.2.le.trans (min_le_right _ _)
  -- the radius of the hole
  obtain ⟨V', hV', hVE'⟩ := hconc (s / 68) (by positivity)
  obtain ⟨t, ⟨ht, hts⟩, htV, htΛ⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (show 0 < s / 10000 by
    positivity)) ((hp.eventually_image_subset hV').and (hsmall hs0))).exists
  set ρ := t / 8 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρt : 8 * ρ = t := by rw [hρ]; ring
  have hρR : ρ / 300 ≤ R := by linarith
  have hW := hp.image_ball_mem_nhds (t := ρ / 300) (by positivity) hρR
  filter_upwards [hΛ _ hW, hVE _ hW, hVE' _ hW] with n hΛ hE hE'
  have hAn (i) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A n i) := (hA n i).1
  have hB := contDiffOn_formPullback (he := he) isOpen_ball hp.contMDiffOn hAn
  have henergy {b η : ℝ} {V : Set M} (hη : 0 ≤ η) (hb : b ≤ R) (hV : p '' ball 0 b ⊆ V)
      (hE : ∫⁻ y in V \ p '' ball 0 (ρ / 300), ENNReal.ofReal (energyDensity he (A n) y)
        ∂frameVolume e ≤ ENNReal.ofReal (η / 68)) :
      ∫⁻ y in {y | ρ / 300 < dist y 0 ∧ dist y 0 < b},
        ENNReal.ofReal (curvatureSq (formPullback he p (A n)) y) ≤ ENNReal.ofReal η := by
    refine (hp.setLIntegral_curvatureSq_le hθ1 (hmeas _ _) (fun y hy => hy.2.trans_le hb)
      hAn).trans ?_
    calc _ ≤ 68 * ENNReal.ofReal (η / 68) := by
          gcongr
          exact (lintegral_mono_set (hmem hρR hb hV)).trans hE
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  have hB' (y : E₄) (hy : y ∈ closedBall 0 R₁) (_ : ρ / 300 < dist y 0) :
      ContDiffAt ℝ ∞ (formPullback he p (A n)) y ∧ ∀ w, (formPullback he p (A n) y w).re = 0 :=
    ⟨hB.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hR₁R hy)),
      re_formPullback fun i => (hA n i).2.1⟩
  have hmain := hgrow (Λ := 4 * Λ) hρ0 (by linarith) hsR₁ hB' hε.le le_rfl hs0.le hsε hR₁Λ
    (henergy hε.le hR₁R.le (hR₁V.trans inter_subset_right) hE)
    (henergy hs0.le (by linarith) (hρt ▸ htV) hE') fun y h1 h2 => ?_
  swap
  · refine (hp.selfDualSq_le (Λ := Λ) (ν := 0) hθ1 (h2.trans hR₁R) hAn fun i => (hΛ _ (hmem hρR
      hR₁R.le (hR₁V.trans inter_subset_left) ⟨y, ⟨h1, h2⟩, rfl⟩) i).trans_eq (by simp)).trans ?_
    gcongr
    exact curvatureSq_nonneg _ _
  have hshell : ball (0 : E₄) s \ closedBall 0 (s / 10000) ⊆ {y | ρ < dist y 0 ∧ dist y 0 < s} :=
    fun y hy => ⟨by
      have h1 : s / 10000 < dist y 0 := not_le.1 hy.2
      linarith, hy.1⟩
  calc _ ≤ 8 * ∫⁻ y in ball 0 s \ closedBall 0 (s / 10000),
          ENNReal.ofReal (curvatureSq (formPullback he p (A n)) y) :=
        hp.setLIntegral_energyDensity_le hθ1 (measurableSet_ball.diff measurableSet_closedBall)
          (sdiff_subset.trans (ball_subset_ball (hsR₁.trans hR₁R.le))) hAn
    _ ≤ 8 * ENNReal.ofReal (C * (s / R₁ * (ε + (4 * Λ) ^ 2 * R₁ ^ 4) + s +
          (4 * Λ) ^ 2 * ρ ^ 4)) := by
        gcongr
        exact (lintegral_mono_set hshell).trans hmain
    _ = ENNReal.ofReal (8 * (C * (s / R₁ * (ε + (4 * Λ) ^ 2 * R₁ ^ 4) + s +
          (4 * Λ) ^ 2 * ρ ^ 4))) := by
        rw [ENNReal.ofReal_mul (p := 8) (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : (4 * Λ) ^ 2 * ρ ^ 4 ≤ s := le_trans (by gcongr; linarith) htΛ
        have h2 : s / R₁ * (ε + (4 * Λ) ^ 2 * R₁ ^ 4) ≤ s / R₁ * (2 * ε) := by
          gcongr
          linarith
        calc _ ≤ 8 * (C * (s / R₁ * (2 * ε) + s + s)) := by gcongr
          _ = _ := by ring

end FurtherProofs.PropertyP
