/-
Gauges of a family of connections on small shells about a point where energy concentrates.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartPatch
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ShellEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.ShellGauge

/-!
# Gauges on shells about a bubble

Let the energy of a family of connections concentrate at a point and nowhere else near it, and let
the self-dual curvature be bounded away from this point, up to a small part of the curvature.  On
small shells about the point the connections have gauges in which they are small in `L⁵`.

## Main results

* `FurtherProofs.PropertyP.exists_shell_gauge`: the gauges.
* `FurtherProofs.PropertyP.IsFrameChart.norm_fderiv_comp_le`,
  `FurtherProofs.PropertyP.IsFrameChart.eLpNorm_comp_le`: functions in adapted charts.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x}

namespace IsFrameChart

variable {he : IsLocalFrameOn I E ∞ e univ} {p : E₄ → M} {r : M → E₄} {R θ : ℝ}

omit [FiniteDimensional ℝ E] in
/-- The images of open sets are open. -/
theorem isOpen_image_of_subset (h : IsFrameChart he p r R θ) {D : Set E₄} (hD : IsOpen D)
    (hDR : D ⊆ ball 0 R) : IsOpen (p '' D) := by
  have h1 : p '' D = p '' ball 0 R ∩ r ⁻¹' D := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mem_image_of_mem p (hDR hx), by rwa [mem_preimage, h.left_inv x (hDR hx)]⟩
    · rintro ⟨⟨x, hx, rfl⟩, hxr⟩
      rw [mem_preimage, h.left_inv x hx] at hxr
      exact mem_image_of_mem p hxr
  rw [h1]
  exact h.contMDiffOn_inv.continuousOn.isOpen_inter_preimage h.isOpen_image hD

/-- **The differential of a function** in an adapted chart. -/
theorem norm_fderiv_comp_le (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1 / 8) {y : E₄}
    (hy : y ∈ ball 0 R) {u : M → ℍ[ℝ]} (hu : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) u (p y)) :
    ‖fderiv ℝ (u ∘ p) y‖ ≤ 4 * ‖toForm (fun i => frameDeriv e i u) (p y)‖ := by
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans (h.abs_sub_le 0 (mem_ball_self h.pos) 0 0)
  set B : Fin 4 → M → ℍ[ℝ] := fun i => frameDeriv e i u
  have h1 : fderiv ℝ (u ∘ p) y = formPullback he p B y := by
    ext1 v
    have h2 := mfderiv_comp y hu
      ((h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h2
    refine (DFunLike.congr_fun h2 v).trans ?_
    refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) u (p y)) (eq_sum_coeff he _)).trans ?_
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  set S := ∑ i, ‖B i (p y)‖
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => norm_nonneg _
  have hS : S ^ 2 ≤ 4 * ‖toForm B (p y)‖ ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖B i (p y)‖)
    rw [PiLp.norm_sq_eq_of_L2]
    simpa using h1
  have h2 (j : Fin 4) : ‖formPullback he p B y (EuclideanSpace.single j 1)‖ ≤
      ‖B j (p y)‖ + 1 / 8 * S := by
    have h3 := norm_le_norm_add_norm_sub' (formPullback he p B y (EuclideanSpace.single j 1))
      (B j (p y))
    have h4 := (h.norm_formPullback_sub_le hy B j).trans (mul_le_mul_of_nonneg_right hθ hS0)
    linarith
  have h3 (j : Fin 4) : ‖formPullback he p B y (EuclideanSpace.single j 1)‖ ^ 2 ≤
      2 * ‖B j (p y)‖ ^ 2 + 1 / 32 * S ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (h2 j) 2).trans ?_
    linarith [sq_nonneg (‖B j (p y)‖ - 1 / 8 * S)]
  have h4 : ‖toForm B (p y)‖ ^ 2 = ∑ j, ‖B j (p y)‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  rw [h1]
  refine le_of_sq_le_sq ((norm_sq_le_sum_single _).trans
    ((Finset.sum_le_sum fun j _ => h3 j).trans ?_)) (by positivity)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← h4, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_pow]
  push_cast
  linarith [sq_nonneg ‖toForm B (p y)‖]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Norms in an adapted chart are bounded by those over the image. -/
theorem eLpNorm_comp_le (h : IsFrameChart he p r R θ) {s : Set E₄} (hs : MeasurableSet s)
    (hsR : s ⊆ ball 0 R) {F : Type*} [NormedAddCommGroup F] {f : M → F} {k : ℝ≥0∞} (hk : 1 ≤ k)
    (hf : AEStronglyMeasurable f ((frameVolume e).restrict (p '' s))) :
    eLpNorm (f ∘ p) k (volume.restrict s) ≤
      2 * eLpNorm f k ((frameVolume e).restrict (p '' s)) := by
  have h1 := (h.restrict_image_le hs hsR).2
  have h2 : (2 : ℝ≥0∞) ^ (1 / k).toReal ≤ 2 := by
    have h3 : (1 / k).toReal ≤ 1 := by
      refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
      rw [ENNReal.ofReal_one, one_div]
      exact ENNReal.inv_le_one.2 hk
    refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two h3).trans_eq (ENNReal.rpow_one 2)
  rw [← eLpNorm_map_measure ((hf.smul_measure 2).mono_measure h1)
    ((h.contMDiffOn.continuousOn.mono hsR).aemeasurable hs)]
  refine (eLpNorm_mono_measure _ h1).trans ((eLpNorm_smul_measure_le _ _ _ _).trans ?_)
  rw [smul_eq_mul]
  gcongr

end IsFrameChart

variable [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Gauges on shells about a bubble.** -/
theorem exists_shell_gauge (he : IsLocalFrameOn I E ∞ e univ) : ∃ θ₀ ν : ℝ, 0 < θ₀ ∧ 0 < ν ∧
    ∀ {κ : Type*} {l : Filter κ} {A : κ → Fin 4 → M → ℍ[ℝ]} {p : E₄ → M} {r : M → E₄} {R θ : ℝ},
      IsFrameChart he p r R θ → θ ≤ θ₀ → (∀ n, IsConnection I q (A n)) →
      (∃ Λ : ℝ, ∃ V ∈ 𝓝 (p 0), ∀ W ∈ 𝓝 (p 0), ∀ᶠ n in l, ∀ y ∈ V \ W, ∀ i,
        ‖selfDualCurvature he (A n) i y‖ ≤ Λ + ν * √(energyDensity he (A n) y)) →
      (∀ ε > 0, ∃ V ∈ 𝓝 (p 0), ∀ W ∈ 𝓝 (p 0), ∀ᶠ n in l,
        ∫⁻ y in V \ W, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤
          ENNReal.ofReal ε) →
      ∃ K ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ ∈ Ioo 0 ρ₀, ∀ᶠ n in l, ∃ v : E₄ → ℍ[ℝ],
        (∀ x, ρ / 2 < ‖x‖ → ‖x‖ < 5 * ρ / 6 → ContDiffAt ℝ ∞ v x ∧ ‖v x‖ = 1) ∧
          eLpNorm (Local.gaugeForm v (formPullback he p (A n))) 5
            (volume.restrict {x | ρ / 2 < ‖x‖ ∧ ‖x‖ < 5 * ρ / 6}) ≤
              ENNReal.ofReal (K * ρ ^ (3 / 10 : ℝ)) := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, hgrow⟩ := exists_lintegral_curvatureSq_hole_le
  obtain ⟨ε₂, C₂, hε₂, hC₂, hgauge⟩ := exists_gauge_shell_of_curvature
  set ε := min ε₁ ε₂ with hε
  have hε0 : 0 < ε := lt_min hε₁ hε₂
  refine ⟨min (1 / 256) (√(ε / 2) / 471), √(ε / 2) / 7, by positivity, by positivity, ?_⟩
  rintro κ l A p r R θ hp hθ hA ⟨Λ, V₁, hV₁, hΛ⟩ hconc
  have hθ0 : 0 ≤ θ := (abs_nonneg _).trans (hp.abs_sub_le 0 (mem_ball_self hp.pos) 0 0)
  have hθ1 : θ ≤ 1 / 256 := hθ.trans (min_le_left _ _)
  have hθ2 : (7 * (√(ε / 2) / 7)) ^ 2 + (471 * θ) ^ 2 ≤ ε := by
    have h1 : 471 * θ ≤ √(ε / 2) := by linarith [min_le_right (1 / 256) (√(ε / 2) / 471)]
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [Real.sq_sqrt (by positivity)] at h2
    rw [mul_div_cancel₀ _ (by norm_num), Real.sq_sqrt (by positivity)]
    linarith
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
  obtain ⟨V, hV, hVE⟩ := hconc (ε₁ / 68) (by positivity)
  obtain ⟨R₁, ⟨hR₁, hR₁R⟩, hR₁V, hR₁Λ⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT hp.pos)
    ((hp.eventually_image_subset (inter_mem hV₁ hV)).and (hsmall hε0))).exists
  set K := 8 * (C₁ * (2 * ε₁ / R₁ + 2)) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨C₂ * √(K + (4 * Λ) ^ 2 * R₁ ^ 3), min (min R₁ ε₁ / 8) (ε₂ / K), by positivity,
    fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := hρ.1
  have hρ8 : 8 * ρ ≤ min R₁ ε₁ := by linarith [hρ.2.le.trans (min_le_left _ _)]
  have hρR₁ : 8 * ρ ≤ R₁ := hρ8.trans (min_le_left _ _)
  have hρε : K * ρ ≤ ε₂ := by
    have h1 := hρ.2.le.trans (min_le_right _ _)
    rwa [le_div_iff₀ hK0, mul_comm] at h1
  -- the radius of the hole
  obtain ⟨V', hV', hVE'⟩ := hconc (8 * ρ / 68) (by positivity)
  obtain ⟨t, ⟨ht, hts⟩, htV, htΛ⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (show 0 < ρ / 250 by
    positivity)) ((hp.eventually_image_subset hV').and (hsmall (show 0 < 8 * ρ by
      positivity)))).exists
  set s := t / 8 with hs
  have hs0 : 0 < s := by positivity
  have hst : 8 * s = t := by rw [hs]; ring
  have hsR : s / 300 ≤ R := by linarith
  have hW := hp.image_ball_mem_nhds (t := s / 300) (by positivity) hsR
  filter_upwards [hΛ _ hW, hVE _ hW, hVE' _ hW] with n hΛ hE hE'
  have hAn (i) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A n i) := (hA n i).1
  have hB := contDiffOn_formPullback (he := he) isOpen_ball hp.contMDiffOn hAn
  have henergy {b η : ℝ} {V : Set M} (hη : 0 ≤ η) (hb : b ≤ R) (hV : p '' ball 0 b ⊆ V)
      (hE : ∫⁻ y in V \ p '' ball 0 (s / 300), ENNReal.ofReal (energyDensity he (A n) y)
        ∂frameVolume e ≤ ENNReal.ofReal (η / 68)) :
      ∫⁻ y in {y | s / 300 < dist y 0 ∧ dist y 0 < b},
        ENNReal.ofReal (curvatureSq (formPullback he p (A n)) y) ≤ ENNReal.ofReal η := by
    refine (hp.setLIntegral_curvatureSq_le hθ1 (hmeas _ _) (fun y hy => hy.2.trans_le hb)
      hAn).trans ?_
    calc _ ≤ 68 * ENNReal.ofReal (η / 68) := by
          gcongr
          exact (lintegral_mono_set (hmem hsR hb hV)).trans hE
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  have hB' (y : E₄) (hy : y ∈ closedBall 0 R₁) : ContDiffAt ℝ ∞ (formPullback he p (A n)) y ∧
      ∀ w, (formPullback he p (A n) y w).re = 0 :=
    ⟨hB.contDiffAt (isOpen_ball.mem_nhds (closedBall_subset_ball hR₁R hy)),
      re_formPullback fun i => (hA n i).2.1⟩
  have hsd (y : E₄) (h1 : s / 300 < dist y 0) (h2 : dist y 0 < R₁) :
      selfDualSq (formPullback he p (A n)) y ≤
        (4 * Λ) ^ 2 + ε * curvatureSq (formPullback he p (A n)) y := by
    refine (hp.selfDualSq_le hθ1 (h2.trans hR₁R) hAn fun i => hΛ _ (hmem hsR hR₁R.le
      (hR₁V.trans inter_subset_left) ⟨y, ⟨h1, h2⟩, rfl⟩) i).trans ?_
    gcongr
    exact curvatureSq_nonneg _ _
  have hmain := hgrow (Λ := 4 * Λ) (r := s) (s := 8 * ρ) hs0 (by linarith) hρR₁
    (fun y hy _ => hB' y hy) hε₁.le le_rfl (by positivity) (hρ8.trans (min_le_right _ _))
    (hR₁Λ.trans (min_le_left _ _))
    (henergy hε₁.le hR₁R.le (hR₁V.trans inter_subset_right) hE)
    (henergy (by positivity) (by linarith) (hst ▸ htV) hE') fun y h1 h2 => (hsd y h1 h2).trans (by
      gcongr
      · exact curvatureSq_nonneg _ _
      · exact min_le_left _ _)
  have hcurv : ∫⁻ y in {y : E₄ | ρ / 250 < ‖y‖ ∧ ‖y‖ < 8 * ρ},
      ENNReal.ofReal (curvatureSq (formPullback he p (A n)) y) ≤ ENNReal.ofReal (K * ρ) := by
    refine (lintegral_mono_set fun y hy => ?_).trans (hmain.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [mem_ofPred_eq, dist_zero_right]
      exact ⟨by linarith [hy.1], hy.2⟩
    · have h1 : (4 * Λ) ^ 2 * s ^ 4 ≤ 8 * ρ := le_trans (by gcongr; linarith) htΛ
      have h2 : 8 * ρ / R₁ * (ε₁ + (4 * Λ) ^ 2 * R₁ ^ 4) ≤ 8 * ρ / R₁ * (2 * ε₁) := by
        gcongr
        linarith [hR₁Λ.trans (min_le_left ε₁ ε₂)]
      calc _ ≤ C₁ * (8 * ρ / R₁ * (2 * ε₁) + 8 * ρ + 8 * ρ) := by gcongr
        _ = _ := by
          rw [hK]
          ring
  have hin {y : E₄} (h1 : ρ / 250 < ‖y‖) (h2 : ‖y‖ < 8 * ρ) :
      s / 300 < dist y 0 ∧ dist y 0 < R₁ := by
    rw [dist_zero_right]
    constructor <;> linarith
  obtain ⟨v, hv, hv5⟩ := hgauge (Λ := 4 * Λ) hρ0
    (fun y h1 h2 => hB' y (mem_closedBall.2 (hin h1 h2).2.le)) (by positivity) hρε
    ((show (4 * Λ) ^ 2 * ρ ^ 4 ≤ (4 * Λ) ^ 2 * R₁ ^ 4 by
      gcongr
      linarith).trans (hR₁Λ.trans (min_le_right _ _))) hcurv
    fun y h1 h2 => (hsd y (hin h1 h2).1 (hin h1 h2).2).trans (by
      gcongr
      · exact curvatureSq_nonneg _ _
      · exact min_le_right _ _)
  refine ⟨v, hv, hv5.trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h1 : √(K * ρ + (4 * Λ) ^ 2 * ρ ^ 4) ≤ √(K + (4 * Λ) ^ 2 * R₁ ^ 3) * ρ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have h2 : (4 * Λ) ^ 2 * ρ ^ 3 ≤ (4 * Λ) ^ 2 * R₁ ^ 3 := by
      gcongr
      linarith
    linarith [mul_le_mul_of_nonneg_right h2 hρ0.le]
  have h2 : ρ ^ (1 / 2 : ℝ) * ρ ^ (-(1 / 5) : ℝ) = ρ ^ (3 / 10 : ℝ) := by
    rw [← Real.rpow_add hρ0]
    norm_num
  calc _ ≤ C₂ * (√(K + (4 * Λ) ^ 2 * R₁ ^ 3) * ρ ^ (1 / 2 : ℝ)) * ρ ^ (-(1 / 5) : ℝ) := by gcongr
    _ = _ := by
      rw [← h2]
      ring

end FurtherProofs.PropertyP
