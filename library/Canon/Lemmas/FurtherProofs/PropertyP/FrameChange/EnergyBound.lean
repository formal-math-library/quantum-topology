/-
Small energy bounds the curvature of anti-self-dual connections, uniformly along a path of frames.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.ChartSystem

/-!
# Epsilon-regularity along a path of frames

The threshold for the energy below which the curvature of anti-self-dual connections is bounded, and
the bound, are the same for all frames of a path over a compact set of times.

## Main results

* `FurtherProofs.PropertyP.IsFramePath.exists_energyDensity_le`
-/

open scoped Manifold ContDiff Quaternion Matrix Topology ENNReal
open Set Filter Manifold Metric MeasureTheory Gauge.CurvatureEstimates

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- Matrices close to one have determinants close to one. -/
theorem exists_abs_det_sub_one_le : ∃ θ > 0, ∀ C : Matrix (Fin 4) (Fin 4) ℝ,
    (∀ i j, |C i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ θ) → |C.det - 1| ≤ 1 / 2 := by
  let o : Fin 4 → Fin 4 → ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ)
  have h1 : Continuous fun C : Fin 4 → Fin 4 → ℝ => (Matrix.of C).det := continuous_id.matrix_det
  have h2 : (Matrix.of o).det = 1 := Matrix.det_one
  obtain ⟨θ, hθ, h⟩ := Metric.continuousAt_iff.1 (h1.continuousAt (x := o)) (1 / 2) (by norm_num)
  refine ⟨θ / 2, half_pos hθ, fun C hC => ?_⟩
  let C' : Fin 4 → Fin 4 → ℝ := C
  have h3 : dist C' o ≤ θ / 2 :=
    (dist_pi_le_iff (half_pos hθ).le).2 fun i => (dist_pi_le_iff (half_pos hθ).le).2 fun j => hC i j
  have h4 := h (h3.trans_lt (half_lt_self hθ))
  rw [h2, Real.dist_eq] at h4
  exact h4.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {f : Λ → Fin 4 → (x : M) → TangentSpace I x} {K : Set M}

/-- One chart is adapted to all frames at nearby times. -/
theorem IsFramePath.exists_isFrameChart [I.Boundaryless] (h : IsFramePath he f K) (t₀ : Λ)
    (x₀ : M) : ∃ (p : E₄ → M) (r : M → E₄) (R τ : ℝ), p 0 = x₀ ∧ 0 < τ ∧
      ∀ t ∈ closedBall t₀ τ, IsFrameChart (h.isLocalFrameOn t) p r R (1 / 256) := by
  obtain ⟨θ, hθ, hdet⟩ := exists_abs_det_sub_one_le
  set θ₁ := min θ (1 / 256)
  have hθ₁ : 0 < θ₁ := lt_min hθ (by norm_num)
  obtain ⟨p, r, R, hp, hp0, -⟩ := PropertyP.exists_isFrameChart (h.isLocalFrameOn t₀) x₀ univ_mem
    (half_pos hθ₁)
  have h1 : ∀ᶠ z in 𝓝 (t₀, (0 : E₄)), ∀ i j, |frameCoeff (h.isLocalFrameOn z.1) p z.2 i j -
      (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| < θ₁ :=
    eventually_all.2 fun i => eventually_all.2 fun j => by
      have h2 := (h.contDiffOn_frameCoeff isOpen_ball hp.contMDiffOn i j).continuousOn.continuousAt
        ((isOpen_univ.prod isOpen_ball).mem_nhds
          (mk_mem_prod (mem_univ t₀) (mem_ball_self (x := (0 : E₄)) hp.pos)))
      refine (h2.sub continuousAt_const).abs.eventually_lt_const ?_
      exact (hp.abs_sub_le 0 (mem_ball_self hp.pos) i j).trans_lt (half_lt_self hθ₁)
  obtain ⟨τ, hτ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have hm : ∀ t ∈ closedBall t₀ (τ / 2), ∀ y ∈ ball (0 : E₄) (min R τ), (t, y) ∈ ball (t₀, 0) τ :=
    fun t ht y hy => by
      rw [← ball_prod_same]
      exact ⟨closedBall_subset_ball (half_lt_self hτ) ht, ball_subset_ball (min_le_right _ _) hy⟩
  have hp' := hp.mono (lt_min hp.pos hτ) (min_le_left R τ)
  refine ⟨p, r, min R τ, τ / 2, hp0, half_pos hτ, fun t ht => ⟨hp'.pos, hp'.contMDiffOn,
    hp'.contMDiffOn_inv, hp'.isOpen_image, hp'.left_inv, hp'.exists_subset_source,
    fun y hy i j => ?_, fun y hy => ?_⟩⟩
  · exact (h2 _ (hm t ht y hy) i j).le.trans (min_le_right _ _)
  · exact hdet _ fun i j => (h2 _ (hm t ht y hy) i j).le.trans (min_le_left _ _)

/-- The square of the curvature of a form in a chart. -/
theorem covNormSq_zero_eq_sum {β : InvariantBracket ℍ[ℝ]} (a : Fin 4 → E₄ → ℍ[ℝ]) (y : E₄) :
    covNormSq β a 0 y = ∑ i, ∑ j, ‖curv β a i j y‖ ^ 2 := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (finTwoArrowEquiv (Fin 4)) _ _ fun _ => rfl

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [FiniteDimensional ℝ Λ]

/-- Epsilon-regularity near a point and a time. -/
theorem IsFramePath.exists_threshold_near [I.Boundaryless] (h : IsFramePath he f K) (t₀ : Λ)
    (x₀ : M) : ∃ s ∈ 𝓝 (t₀, x₀), ∃ ε > 0, ∀ x, ∀ V ∈ 𝓝 x, ∃ V' ∈ 𝓝 x, ∃ N : ℝ, ∀ t, (t, x) ∈ s →
      ∀ A : Fin 4 → M → ℍ[ℝ], (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) →
      (∀ i, ∀ y ∈ V, selfDualCurvature (h.isLocalFrameOn t) A i y = 0) →
      ∫⁻ y in V, ENNReal.ofReal (energyDensity (h.isLocalFrameOn t) A y) ∂frameVolume (f t) ≤
        ENNReal.ofReal ε → ∀ y ∈ V', energyDensity (h.isLocalFrameOn t) A y ≤ N := by
  obtain ⟨p, r, R, τ, rfl, hτ, hp⟩ := h.exists_isFrameChart t₀ x₀
  have ht₀ := hp t₀ (mem_closedBall_self hτ.le)
  have hR := ht₀.pos
  have hdet : ∀ t, ∀ y ∈ ball 0 R, (frameCoeff (h.isLocalFrameOn t) p y).det ≠ 0 := fun t y hy => by
    rw [frameCoeff_eq_transpose_mul (h.isLocalFrameOn t₀) (h.isLocalFrameOn t), Matrix.det_mul,
      Matrix.det_transpose]
    refine mul_ne_zero (isUnit_det_frameMatrix _ (h.isLocalFrameOn t₀) _).ne_zero fun h0 => ?_
    have := ht₀.abs_det_sub_le y hy
    rw [h0] at this
    norm_num at this
  obtain ⟨G, b, hs, hsol⟩ := h.exists_isSystem ht₀.contMDiffOn (isCompact_closedBall t₀ τ) hdet
    (fun t ht y hy i j => by
      have h1 := (hp t ht).abs_sub_le y hy i j
      have h2 : |(1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ 1 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      have h3 := abs_add_le (frameCoeff (h.isLocalFrameOn t) p y i j -
        (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) ((1 : Matrix (Fin 4) (Fin 4) ℝ) i j)
      rw [sub_add_cancel] at h3
      linarith) hR
  obtain ⟨ε, hε, hthr⟩ := exists_local_energy_threshold hs one_pos
  have hopen : ∀ c ∈ ball (0 : E₄) R, ∀ σ > 0, p '' ball c σ ∈ 𝓝 (p c) := fun c hc σ hσ => by
    have h1 := ht₀.isOpen_image.mem_nhds (mem_image_of_mem p hc)
    have h2 := (ht₀.contMDiffOn_inv.continuousOn.continuousAt h1).eventually_mem
      (isOpen_ball.mem_nhds (by rw [ht₀.left_inv c hc]; exact mem_ball_self hσ))
    filter_upwards [h1, h2]
    rintro _ ⟨y, hy, rfl⟩ hy'
    exact ⟨y, by rwa [ht₀.left_inv y hy] at hy', rfl⟩
  refine ⟨closedBall t₀ τ ×ˢ (p '' ball 0 (R / 4)), prod_mem_nhds (closedBall_mem_nhds t₀ hτ)
    (hopen 0 (mem_ball_self hR) _ (by positivity)), ε / 68, by positivity, fun x V hV => ?_⟩
  by_cases hx : x ∈ p '' ball 0 (R / 4)
  swap
  · exact ⟨univ, univ_mem, 0, fun t ht => absurd ht.2 hx⟩
  obtain ⟨c, hc, rfl⟩ := hx
  have hcR : c ∈ ball (0 : E₄) R := ball_subset_ball (by linarith) hc
  -- a ball in the chart
  obtain ⟨σ₀, hσ₀, hσ₀V⟩ := Metric.mem_nhds_iff.1
    ((ht₀.contMDiffOn.continuousOn.continuousAt (isOpen_ball.mem_nhds hcR)).preimage_mem_nhds hV)
  obtain ⟨σ, hσ, hσV, hσR, hσ1⟩ : ∃ σ > 0, σ ≤ σ₀ ∧ σ ≤ R / 4 ∧ σ ≤ 1 :=
    ⟨min σ₀ (min (R / 4) 1), by positivity, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hσU : ball c σ ⊆ ball 0 (R / 2) := ball_subset_ball' (by linarith [mem_ball.1 hc])
  have hUR : ball (0 : E₄) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have hpV : ∀ y ∈ ball c σ, p y ∈ V := fun y hy => hσ₀V (ball_subset_ball hσV hy)
  refine ⟨p '' ball c (σ / 4), hopen c hcR _ (by positivity), 4 * (1 / σ ^ 2) ^ 2,
    fun t ht A hA hASD hE => ?_⟩
  set a : Fin 4 → E₄ → ℍ[ℝ] := fun i y =>
    formPullback (h.isLocalFrameOn t) p A y (EuclideanSpace.single i 1) with ha
  have hpt := hp t ht.1
  have hcov : ∀ y ∈ ball c σ, covNormSq quaternionBracket a 0 y =
      ∑ i, ∑ j, ‖Local.formCurvature (formPullback (h.isLocalFrameOn t) p A) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ^ 2 := fun y hy => by
    rw [covNormSq_zero_eq_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [(curv_formPullback _ isOpen_ball hpt.contMDiffOn hA (hUR (hσU hy)) i j).1]
  have hsub : ball c (σ / 2) ⊆ ball c σ := ball_subset_ball (by linarith)
  have h1 := hthr ⟨t, ht.1⟩ c σ hσ hσ1 hσU a
    (fun i => ((contDiffOn_formPullback isOpen_ball hpt.contMDiffOn hA).mono
      (hσU.trans hUR)).clm_apply contDiffOn_const)
    (hsol ⟨t, ht.1⟩ (ball c σ) isOpen_ball hσU A hA (fun i y hy => hASD i _ (hpV y hy)) a ha) (by
      rw [setIntegral_congr_fun measurableSet_ball fun y hy => hcov y (hsub hy)]
      refine (hpt.integral_sum_norm_formCurvature_sq_le le_rfl measurableSet_ball
        ((hsub.trans hσU).trans hUR) hA (ε := ε / 68) (by positivity)
        ((lintegral_mono_set ?_).trans hE)).trans_eq (by ring)
      rintro _ ⟨y, hy, rfl⟩
      exact hpV y (hsub hy))
  rintro _ ⟨y, hy, rfl⟩
  have hy' : y ∈ ball c σ := ball_subset_ball (by linarith) hy
  have h2 : √(covNormSq quaternionBracket a 0 y) ≤ 1 / σ ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h1 y hy
  have h3 := hpt.energyDensity_le le_rfl (hUR (hσU hy')) hA
  rw [← hcov y hy', ← Real.sq_sqrt (covNormSq_nonneg 0 y)] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2)
    (by norm_num))

/-- **Epsilon-regularity along a path of frames.**  On a compact set there is one threshold for the
energy near a point below which the curvature there is bounded, for all times in a compact set. -/
theorem IsFramePath.exists_energyDensity_le [I.Boundaryless] (h : IsFramePath he f K) {L : Set M}
    (hL : IsCompact L) {S : Set Λ} (hS : IsCompact S) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ L, ∀ V ∈ 𝓝 x, ∃ V' ∈ 𝓝 x, ∃ N : ℝ, ∀ t ∈ S,
      ∀ A : Fin 4 → M → ℍ[ℝ], (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) →
      (∀ i, ∀ y ∈ V, selfDualCurvature (h.isLocalFrameOn t) A i y = 0) →
      ∫⁻ y in V, ENNReal.ofReal (energyDensity (h.isLocalFrameOn t) A y) ∂frameVolume (f t) ≤
        ENNReal.ofReal ε₀ → ∀ y ∈ V', energyDensity (h.isLocalFrameOn t) A y ≤ N := by
  have key := (hS.prod hL).induction_on
    (p := fun s => ∃ ε > 0, ∀ x, ∀ V ∈ 𝓝 x, ∃ V' ∈ 𝓝 x, ∃ N : ℝ, ∀ t, (t, x) ∈ s →
      ∀ A : Fin 4 → M → ℍ[ℝ], (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) →
      (∀ i, ∀ y ∈ V, selfDualCurvature (h.isLocalFrameOn t) A i y = 0) →
      ∫⁻ y in V, ENNReal.ofReal (energyDensity (h.isLocalFrameOn t) A y) ∂frameVolume (f t) ≤
        ENNReal.ofReal ε → ∀ y ∈ V', energyDensity (h.isLocalFrameOn t) A y ≤ N)
    ⟨1, one_pos, fun x V hV => ⟨univ, univ_mem, 0, fun t ht => ht.elim⟩⟩
    (fun s s' hss' ⟨ε, hε, h1⟩ => ⟨ε, hε, fun x V hV => by
      obtain ⟨V', hV', N, h2⟩ := h1 x V hV
      exact ⟨V', hV', N, fun t ht => h2 t (hss' ht)⟩⟩)
    (fun s s' ⟨ε, hε, h1⟩ ⟨ε', hε', h1'⟩ => ⟨min ε ε', lt_min hε hε', fun x V hV => by
      obtain ⟨V₁, hV₁, N, h2⟩ := h1 x V hV
      obtain ⟨V₂, hV₂, N', h2'⟩ := h1' x V hV
      refine ⟨V₁ ∩ V₂, inter_mem hV₁ hV₂, max N N', fun t ht A hA hF hE y hy => ?_⟩
      rcases ht with ht | ht
      · exact (h2 t ht A hA hF (hE.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) y hy.1).trans
          (le_max_left _ _)
      · exact (h2' t ht A hA hF (hE.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) y
          hy.2).trans (le_max_right _ _)⟩)
    fun z _ => by
      obtain ⟨s, hs, h1⟩ := h.exists_threshold_near z.1 z.2
      exact ⟨s, mem_nhdsWithin_of_mem_nhds hs, h1⟩
  obtain ⟨ε, hε, h1⟩ := key
  refine ⟨ε, hε, fun x hx V hV => ?_⟩
  obtain ⟨V', hV', N, h2⟩ := h1 x V hV
  exact ⟨V', hV', N, fun t ht => h2 t ⟨ht, hx⟩⟩

end FurtherProofs.PropertyP

end
