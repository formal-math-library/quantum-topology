/-
Connections with small energy near a point have no concentration of energy there.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.EnergyGrowth

/-!
# Small energy does not concentrate

Connections whose energy near a point is below a fixed constant and whose self-dual curvature is
bounded there, up to a small multiple of the curvature, have arbitrarily small energy on small
neighbourhoods of the point, uniformly.

## Main results

* `FurtherProofs.PropertyP.exists_forall_energy_le`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]

/-- **Small energy does not concentrate** where the self-dual curvature is bounded, up to a small
multiple of the curvature. -/
theorem exists_forall_energy_le (I : ModelWithCorners ℝ E H) [I.Boundaryless] :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [MeasurableSpace M] [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
      (he : IsLocalFrameOn I E ∞ e univ) {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
      {κ : Type*} {l : Filter κ} {A : κ → Fin 4 → M → ℍ[ℝ]} {x : M},
      (∀ n, IsConnection I q (A n)) →
      (∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤
        ENNReal.ofReal ε₀) →
      (∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
        ‖selfDualCurvature he (A n) i y‖ ≤ Λ + ε₀ * √(energyDensity he (A n) y)) →
      ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
        ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤
          ENNReal.ofReal ε := by
  obtain ⟨ε₁, C, hε₁, hC, hgrow⟩ := exists_integral_curvatureSq_le
  have hsq (a k : ℝ) (ha : 0 < a) (hk : 0 < k) : (k * min a (√(ε₁ / 2) / k)) ^ 2 ≤ ε₁ / 2 := by
    have h1 : k * min a (√(ε₁ / 2) / k) ≤ √(ε₁ / 2) := by
      rw [← le_div_iff₀' hk]
      exact min_le_right _ _
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (Real.sq_sqrt (by positivity))
  set θ : ℝ := min (1 / 256) (√(ε₁ / 2) / 471)
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 256 := min_le_left _ _
  set ε₀ : ℝ := min (ε₁ / 68) (√(ε₁ / 2) / 7)
  have hθ2 : (7 * ε₀) ^ 2 + (471 * θ) ^ 2 ≤ ε₁ := by
    linarith [hsq (1 / 256) 471 (by norm_num) (by norm_num), hsq (ε₁ / 68) 7 (by positivity)
      (by norm_num)]
  refine ⟨ε₀, by positivity, ?_⟩
  intro M _ _ _ _ _ e he G _ _ q κ l A x hA ⟨V₁, hV₁, hE⟩ ⟨Λ, V₂, hV₂, hΛ⟩ ε hε
  obtain ⟨p, r, R₀, hp, rfl, hpV⟩ := exists_isFrameChart he x (inter_mem hV₁ hV₂) hθ0
  set R := R₀ / 2
  have hR : 0 < R := half_pos hp.pos
  have hRR : closedBall (0 : E₄) R ⊆ ball 0 R₀ := closedBall_subset_ball (half_lt_self hp.pos)
  set T := ε₁ + (4 * Λ) ^ 2 * R ^ 4
  have hT : 0 < T := by positivity
  -- the radius of the small ball
  set s := min R (ε * R / (8 * C * T))
  have hs : 0 < s := by positivity
  have hsε : 8 * (C * (s / R * T)) ≤ ε := by
    have h1 : s ≤ ε * R / (8 * C * T) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    rw [show 8 * (C * (s / R * T)) = s * (8 * C * T) / R by ring, div_le_iff₀ hR]
    exact h1
  have hsR : s ≤ R := min_le_left _ _
  have hsR₀ : s ≤ R₀ := hsR.trans (half_le_self hp.pos.le)
  refine ⟨p '' ball 0 s, (hp.mono hs hsR₀).isOpen_image.mem_nhds
    (mem_image_of_mem p (mem_ball_self hs)), ?_⟩
  filter_upwards [hE, hΛ] with n hE hΛ
  have hAn (i) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A n i) := (hA n i).1
  have hB := (contDiffOn_formPullback (he := he) isOpen_ball hp.contMDiffOn hAn).mono hRR
  have hi := integrableOn_curvatureSq hR hB
  have h1 : ∫ y in ball 0 R, curvatureSq (formPullback he p (A n)) y ≤ ε₁ := by
    refine (hp.integral_sum_norm_formCurvature_sq_le hθ1 measurableSet_ball
      (ball_subset_closedBall.trans hRR) hAn (ε := ε₀) (by positivity)
      ((lintegral_mono_set ?_).trans hE)).trans ?_
    swap
    · linarith [min_le_left (ε₁ / 68) (√(ε₁ / 2) / 7)]
    exact (image_mono (ball_subset_closedBall.trans hRR)).trans (hpV.trans inter_subset_left)
  have h2 := hgrow (f := fun _ => 0) (Λ := 4 * Λ) hB
    (fun y _ => re_formPullback fun i => (hA n i).2.1) (integrable_zero _ _ _)
    (fun _ _ => le_rfl) h1 le_rfl (fun y hy => ?_) hs hsR
  swap
  · have hy' := hRR (ball_subset_closedBall hy)
    refine (hp.selfDualSq_le hθ1 hy' hAn (hΛ _ (hpV (mem_image_of_mem p hy')).2)).trans ?_
    rw [add_zero]
    gcongr
    exact curvatureSq_nonneg _ _
  rw [integral_zero, add_zero] at h2
  calc _ ≤ 8 * ∫⁻ y in ball 0 s, ENNReal.ofReal (curvatureSq (formPullback he p (A n)) y) :=
        hp.setLIntegral_energyDensity_le hθ1 measurableSet_ball (ball_subset_ball hsR₀) hAn
    _ ≤ 8 * ENNReal.ofReal (C * (s / R * T)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi.mono_set (ball_subset_ball hsR))
          (ae_of_all _ (curvatureSq_nonneg _))]
        gcongr
    _ ≤ ENNReal.ofReal ε := by
        refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal hsε)
        rw [ENNReal.ofReal_mul (p := 8) (by norm_num), ENNReal.ofReal_ofNat]

end FurtherProofs.PropertyP
