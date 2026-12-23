/-
Sets covered by few small balls are thin.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Thin.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet

/-!
# Thin sets from covers by balls

Let a closed manifold of dimension `n ≥ 2`, or a compact part of a manifold, be immersed in a normed
space. A closed subset whose image is covered by about `r ^ (2 - n)` balls of radius `r`, for every
small `r`, is thin: the volume of the manifold inside a ball is at most a multiple of the power of
its radius, and the product of cutoff functions at the balls has derivatives of size `1 / r` there.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.exists_volume_inter_preimage_ball_le`: volumes inside
  balls.
* `FurtherProofs.InstantonKnot.isThin_of_cover_of_isCompact`: the theorem.
* `FurtherProofs.InstantonKnot.isThin_of_cover`: subsets of closed manifolds in about `1 / r`
  balls.
-/

open Set Module MeasureTheory Manifold Filter Topology Metric
open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A map whose strict derivative is injective spreads points near the base point apart. -/
theorem exists_nhds_norm_sub_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F}
    {a : E} (hf : HasStrictFDerivAt f f' a) (hi : Function.Injective f') :
    ∃ k : ℝ, 0 < k ∧ ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y ∈ U, ‖x - y‖ ≤ k * ‖f x - f y‖ := by
  obtain ⟨K, hK0, hK⟩ := (f' : E →ₗ[ℝ] F).injective_iff_antilipschitz.1 hi
  have hK1 : (0 : ℝ) < K := by exact_mod_cast hK0
  have h1 := hf.isLittleO.def (c := (K : ℝ)⁻¹ / 2) (by positivity)
  rw [nhds_prod_eq] at h1
  obtain ⟨U, hU, hUU⟩ := (eventually_prod_self_iff
    (r := fun x y => ‖f x - f y - f' (x - y)‖ ≤ (K : ℝ)⁻¹ / 2 * ‖x - y‖)).1 h1
  refine ⟨2 * K, by positivity, U, hU, fun x hx y hy => ?_⟩
  have h2 := hUU x hx y hy
  have h3 : ‖x - y‖ ≤ K * ‖f' (x - y)‖ := by
    simpa [dist_eq_norm, ← map_sub] using hK.le_mul_dist x y
  have h4 : ‖f' (x - y)‖ ≤ ‖f x - f y‖ + (K : ℝ)⁻¹ / 2 * ‖x - y‖ := by
    have := norm_sub_le (f x - f y) (f x - f y - f' (x - y))
    rw [sub_sub_cancel] at this
    linarith
  have h5 : ‖x - y‖ ≤ K * ‖f x - f y‖ + ‖x - y‖ / 2 := by
    refine (h3.trans (mul_le_mul_of_nonneg_left h4 hK1.le)).trans_eq ?_
    field_simp
  linarith

/-- A ball contains few points with distances of the order of its radius. -/
theorem exists_card_le_of_separated (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (R : ℝ) : ∃ m : ℕ, ∀ r : ℝ, 0 < r → ∀ (s : Finset W) (w : W),
      (∀ p ∈ s, p ∈ ball w (R * r)) → (∀ p ∈ s, ∀ q ∈ s, p ≠ q → r ≤ ‖p - q‖) → s.card ≤ m := by
  obtain ⟨t, ht, hR⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall (0 : W) R).totallyBounded (1 / 2) (by norm_num)
  refine ⟨ht.toFinset.card, fun r hr s w hs hsep => ?_⟩
  have h1 : ∀ p ∈ s, ∃ y ∈ t, ‖r⁻¹ • (p - w) - y‖ < 1 / 2 := fun p hp => by
    have h2 : r⁻¹ • (p - w) ∈ closedBall (0 : W) R := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        ← div_eq_inv_mul, div_le_iff₀ hr]
      exact (mem_ball_iff_norm.1 (hs p hp)).le
    simpa [dist_eq_norm] using hR h2
  choose! f hf hfd using h1
  refine Finset.card_le_card_of_injOn f (fun p hp => by simpa using hf p hp) fun p hp q hq hpq => ?_
  by_contra hne
  have h3 : ‖r⁻¹ • (p - q)‖ < 1 := by
    have h4 := norm_sub_le (r⁻¹ • (p - w) - f p) (r⁻¹ • (q - w) - f q)
    have h5 : r⁻¹ • (p - w) - f p - (r⁻¹ • (q - w) - f q) = r⁻¹ • (p - q) := by
      rw [hpq]
      module
    rw [h5] at h4
    linarith [hfd p hp, hfd q hq]
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← div_eq_inv_mul, div_lt_one hr] at h3
  exact h3.not_ge (hsep p hp q hq hne)

/-- A finite set contains one with large distances, near which it lies. -/
theorem exists_separated_subset {W : Type*} [NormedAddCommGroup W] {r : ℝ} (hr : 0 ≤ r)
    (s : Finset W) :
    ∃ t ⊆ s, (∀ p ∈ t, ∀ q ∈ t, p ≠ q → r ≤ ‖p - q‖) ∧ ∀ p ∈ s, ∃ q ∈ t, ‖p - q‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, by simp, by simp⟩
  | insert a s _ ih =>
    obtain ⟨t, hts, ht, hs⟩ := ih
    by_cases h : ∃ q ∈ t, ‖a - q‖ ≤ r
    · exact ⟨t, hts.trans (Finset.subset_insert a s), ht, fun p hp =>
        (Finset.mem_insert.1 hp).elim (fun hpa => hpa ▸ h) (hs p)⟩
    · push Not at h
      refine ⟨insert a t, Finset.insert_subset_insert a hts, fun p hp q hq hpq => ?_,
        fun p hp => ?_⟩
      · rcases Finset.mem_insert.1 hp with h₁ | h₁ <;> rcases Finset.mem_insert.1 hq with h₂ | h₂
        · exact absurd (h₁.trans h₂.symm) hpq
        · exact h₁ ▸ (h q h₂).le
        · exact norm_sub_rev q p ▸ h₂ ▸ (h p h₁).le
        · exact ht p h₁ q h₂ hpq
      · rcases Finset.mem_insert.1 hp with rfl | hp
        · exact ⟨p, Finset.mem_insert_self p t, by simpa using hr⟩
        · exact (hs p hp).imp fun q hq => ⟨Finset.mem_insert_of_mem hq.1, hq.2⟩

/-- **Cutoff functions at small balls**: functions that vanish near the given points and are one off
larger balls, with derivatives inversely proportional to the radius. -/
theorem exists_cutoff_balls (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] : ∃ K : ℝ≥0, ∀ r : ℝ, 0 < r → ∀ s : Finset W, ∃ g : W → ℝ,
      ContDiff ℝ ∞ g ∧ (∀ w, g w ∈ Icc (0 : ℝ) 1) ∧ (∀ p ∈ s, ∀ w ∈ ball p (2 * r), g w = 0) ∧
        (∀ w, ‖1 - g w‖ ≤ ∑ p ∈ s, (ball p (4 * r)).indicator 1 w) ∧
          ∀ w, ‖fderiv ℝ g w‖ ≤ K / r * ∑ p ∈ s, (ball p (4 * r)).indicator 1 w := by
  let b : ContDiffBump (0 : W) := ⟨2, 3, by norm_num, by norm_num⟩
  obtain ⟨K, hK⟩ := (b.hasCompactSupport.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero)
  refine ⟨K.toNNReal, fun r hr s => ?_⟩
  classical
  let f (p w : W) : ℝ := 1 - b (r⁻¹ • (w - p))
  have hf : ∀ p w, f p w ∈ Icc (0 : ℝ) 1 := fun p w =>
    ⟨sub_nonneg.2 b.le_one, sub_le_self _ b.nonneg⟩
  have hfs : ∀ p, ContDiff ℝ ∞ (f p) := fun p =>
    contDiff_const.sub (b.contDiff.comp (contDiff_const.smul (contDiff_id.sub contDiff_const)))
  have hn : ∀ p w : W, dist (r⁻¹ • (w - p)) 0 = r⁻¹ * dist w p := fun p w => by
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, dist_eq_norm]
  have hf1 : ∀ p w, w ∉ ball p (4 * r) → f p =ᶠ[𝓝 w] fun _ => 1 := fun p w hw => by
    have h : 3 * r < dist w p := (by linarith : 3 * r < 4 * r).trans_le (not_lt.1 hw)
    filter_upwards [(isOpen_lt continuous_const (continuous_id.dist continuous_const)).mem_nhds h]
      with w' hw'
    have h1 : b (r⁻¹ • (w' - p)) = 0 := b.zero_of_le_dist (by
      rw [hn, ← div_eq_inv_mul, le_div_iff₀ hr]
      exact (show 3 * r < dist w' p from hw').le)
    simp [f, h1]
  have hs1 : ∀ w, (∃ p ∈ s, w ∈ ball p (4 * r)) →
      (1 : ℝ) ≤ ∑ p ∈ s, (ball p (4 * r)).indicator 1 w := fun w ⟨p, hp, hw⟩ =>
    (indicator_of_mem hw (1 : W → ℝ)).ge.trans (Finset.single_le_sum
      (f := fun p => (ball p (4 * r)).indicator (1 : W → ℝ) w)
      (fun q _ => indicator_nonneg (fun _ _ => zero_le_one) w) hp)
  refine ⟨fun w => ∏ p ∈ s, f p w, contDiff_prod fun p _ => hfs p, fun w =>
    ⟨Finset.prod_nonneg fun p _ => (hf p w).1, Finset.prod_le_one (fun p _ => (hf p w).1)
      fun p _ => (hf p w).2⟩, fun p hp w hw => ?_, fun w => ?_, fun w => ?_⟩
  · refine Finset.prod_eq_zero hp ?_
    have h1 : b (r⁻¹ • (w - p)) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall, hn, ← div_eq_inv_mul, div_le_iff₀ hr]
      exact (mem_ball.1 hw).le)
    simp [f, h1]
  · by_cases h : ∃ p ∈ s, w ∈ ball p (4 * r)
    · refine le_trans ?_ (hs1 w h)
      rw [Real.norm_of_nonneg (sub_nonneg.2 (Finset.prod_le_one (fun p _ => (hf p w).1)
        fun p _ => (hf p w).2))]
      exact sub_le_self _ (Finset.prod_nonneg fun p _ => (hf p w).1)
    · push Not at h
      change ‖1 - ∏ p ∈ s, f p w‖ ≤ _
      rw [Finset.prod_eq_one fun p hp => (hf1 p w (h p hp)).self_of_nhds, sub_self, norm_zero]
      exact Finset.sum_nonneg fun p _ => indicator_nonneg (fun _ _ => zero_le_one) w
  · have hd : ∀ p ∈ s, HasFDerivAt (f p) (fderiv ℝ (f p) w) w := fun p _ =>
      ((hfs p).differentiable (by simp) w).hasFDerivAt
    rw [(HasFDerivAt.finsetProd hd).fderiv, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
    · rw [Real.norm_of_nonneg (Finset.prod_nonneg fun q _ => (hf q w).1)]
      exact Finset.prod_le_one (fun q _ => (hf q w).1) fun q _ => (hf q w).2
    · by_cases h : w ∈ ball p (4 * r)
      · have h1 : HasFDerivAt (fun w => r⁻¹ • (w - p)) (r⁻¹ • ContinuousLinearMap.id ℝ W) w :=
          ((hasFDerivAt_id w).sub_const p).const_smul r⁻¹
        have h2 := ((b.contDiff.differentiable (n := 1) one_ne_zero _).hasFDerivAt.comp w
          h1).const_sub 1
        rw [indicator_of_mem h, Pi.one_apply, mul_one, show fderiv ℝ (f p) w = _ from h2.fderiv,
          norm_neg, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id, norm_smul,
          norm_inv, Real.norm_of_nonneg hr.le, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right ((hK _).trans (Real.le_coe_toNNReal K)) hr.le
      · rw [(hf1 p w h).fderiv_eq, fderiv_fun_const, indicator_of_notMem h, mul_zero]
        simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M] {n : ℕ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W}

namespace MetricFrame

variable (T : MetricFrame I M n)

/-- Near a point an immersion into a normed space spreads the points apart, so the part inside a
ball has the volume of a ball at most. -/
theorem exists_nhds_volume_le (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (c : M)
    (hd : Function.Injective (mfderiv I 𝓘(ℝ, W) e c)) : ∃ K : ℝ≥0, ∃ U : Set M, IsOpen U ∧ c ∈ U ∧
      ∀ x ∈ U, ∀ r : ℝ, 0 ≤ r →
        T.volume (U ∩ e ⁻¹' ball (e x) r) ≤ K * ENNReal.ofReal r ^ n := by
  have : Nonempty M := ⟨c⟩
  let φ := extChartAt I c
  have hy : φ c ∈ φ.target := mem_extChartAt_target c
  have ho : IsOpen φ.target := isOpen_extChartAt_target_of_boundaryless c
  have hs : ContMDiffAt 𝓘(ℝ, E) I ∞ φ.symm (φ c) :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) c).contMDiffAt (ho.mem_nhds hy)
  have hf : ContDiffAt ℝ ∞ (e ∘ φ.symm) (φ c) :=
    contMDiffAt_iff_contDiffAt.1 (he.contMDiffAt.comp (φ c) hs)
  have hi : Function.Injective (fderiv ℝ (e ∘ φ.symm) (φ c)) := by
    obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt_symm (I := I) c hy
    have hc : φ.symm (φ c) = c := extChartAt_to_inv c
    have h1 : fderiv ℝ (e ∘ φ.symm) (φ c) =
        (mfderiv I 𝓘(ℝ, W) e (φ.symm (φ c))).comp (mfderiv 𝓘(ℝ, E) I φ.symm (φ c)) := by
      rw [← mfderiv_eq_fderiv]
      exact mfderiv_comp (φ c) (he.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
    rw [h1, ← hL]
    have h2 : Function.Injective (mfderiv I 𝓘(ℝ, W) e (φ.symm (φ c))) := by rw [hc]; exact hd
    exact h2.comp L.injective
  obtain ⟨k, hk, V, hV, hVk⟩ := exists_nhds_norm_sub_le
    (hf.hasStrictFDerivAt (by simp)) hi
  set C := chartDensity T.frame c (φ c) + 1
  have hC : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨T.chartDensity_ne_top c hy, ENNReal.one_ne_top⟩
  let μ := (finBasis ℝ E).addHaar
  have hO : IsOpen (φ.target ∩ chartDensity T.frame c ⁻¹' Iio C) :=
    (T.continuousOn_chartDensity c).isOpen_inter_preimage ho isOpen_Iio
  set U := φ.source ∩ φ ⁻¹' (interior V ∩ (φ.target ∩ chartDensity T.frame c ⁻¹' Iio C))
  have hU : IsOpen U := (continuousOn_extChartAt (I := I) c).isOpen_inter_preimage
    (isOpen_extChartAt_source c) (isOpen_interior.inter hO)
  have hcU : c ∈ U := ⟨mem_extChartAt_source c, mem_interior_iff_mem_nhds.2 hV, hy,
    ENNReal.lt_add_right (T.chartDensity_ne_top c hy) one_ne_zero⟩
  refine ⟨(C * ENNReal.ofReal (k ^ n) * μ (ball 0 1)).toNNReal, U, hU, hcU, fun x hx r hr => ?_⟩
  have hA : IsOpen (U ∩ e ⁻¹' ball (e x) r) := hU.inter (isOpen_ball.preimage he.continuous)
  have hA' : ∀ y ∈ φ.symm ⁻¹' (U ∩ e ⁻¹' ball (e x) r) ∩ φ.target,
      chartDensity T.frame c y ≤ C ∧ y ∈ closedBall (φ x) (k * r) := fun y hy => by
    have h1 := hy.1.1.2
    rw [mem_preimage, φ.right_inv hy.2] at h1
    refine ⟨h1.2.2.le, ?_⟩
    rw [mem_closedBall, dist_eq_norm]
    refine (hVk y (interior_subset h1.1) (φ x) (interior_subset hx.2.1)).trans
      (mul_le_mul_of_nonneg_left ?_ hk.le)
    have h2 := hy.1.2
    rw [mem_preimage, mem_ball, dist_eq_norm] at h2
    rw [Function.comp_apply, Function.comp_apply, φ.left_inv hx.1]
    exact h2.le
  rw [frameVolume_apply_of_subset _ c hA.measurableSet fun x hx => by
    rw [← extChartAt_source I]; exact hx.1.1]
  refine (chartVolume_le_mul T.frame c hA fun y h => (hA' y h).1).trans ?_
  refine (mul_le_mul_right (measure_mono fun y h => (hA' y h).2) C).trans_eq ?_
  have h1 : μ (closedBall (φ x) (k * r)) = ENNReal.ofReal ((k * r) ^ n) * μ (ball 0 1) :=
    (μ.addHaar_closedBall (φ x) (by positivity)).trans
      (congrArg (fun d => ENNReal.ofReal ((k * r) ^ d) * μ (ball 0 1)) T.finrank_eq)
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top hC ENNReal.ofReal_ne_top)
    measure_ball_lt_top.ne)]
  refine (congrArg (C * ·) h1).trans ?_
  rw [mul_pow, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hr]
  ring

/-- **Volumes inside balls**: let a compact part of a manifold be immersed in a normed space.  The
volume of its part inside a ball is at most a multiple of the power of the radius. -/
theorem exists_volume_inter_preimage_ball_le (he : ContMDiff I 𝓘(ℝ, W) ∞ e) {L : Set M}
    (hL : IsCompact L) (hd : ∀ x ∈ L, Function.Injective (mfderiv I 𝓘(ℝ, W) e x)) :
    ∃ K : ℝ≥0, ∀ (p : W) (r : ℝ), 0 ≤ r →
      T.volume (L ∩ e ⁻¹' ball p r) ≤ K * ENNReal.ofReal r ^ n := by
  choose! K U hU hcU hK using fun c hc => T.exists_nhds_volume_le he c (hd c hc)
  obtain ⟨s, hsL, hs⟩ := hL.elim_nhds_subcover U fun x hx => (hU x hx).mem_nhds (hcU x hx)
  refine ⟨(∑ c ∈ s, K c) * 2 ^ n, fun p r hr => ?_⟩
  have h1 : L ∩ e ⁻¹' ball p r ⊆ ⋃ c ∈ s, U c ∩ e ⁻¹' ball p r := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.1 (hs hx.1)
    exact mem_iUnion₂.2 ⟨c, hc, hxc, hx.2⟩
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have h2 : ∀ c ∈ s, T.volume (U c ∩ e ⁻¹' ball p r) ≤ K c * ENNReal.ofReal (2 * r) ^ n :=
    fun c hc => by
      rcases (U c ∩ e ⁻¹' ball p r).eq_empty_or_nonempty with h | ⟨x, hx⟩
      · rw [h, measure_empty]
        exact zero_le
      · have h3 : U c ∩ e ⁻¹' ball p r ⊆ U c ∩ e ⁻¹' ball (e x) (2 * r) := fun y hy => by
          have h4 : dist (e y) p < r := hy.2
          have h5 : dist (e x) p < r := hx.2
          refine ⟨hy.1, ?_⟩
          have := dist_triangle_right (e y) (e x) p
          show dist (e y) (e x) < 2 * r
          linarith
        exact (measure_mono h3).trans (hK c (hsL c hc) x hx.1 (2 * r) (by positivity))
  refine (Finset.sum_le_sum h2).trans_eq ?_
  rw [← Finset.sum_mul, ENNReal.ofReal_mul (by positivity), mul_pow]
  push_cast
  rw [ENNReal.ofReal_ofNat]
  ring

omit [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M] in
/-- The derivatives of a smooth map along the frame are bounded on compact sets. -/
theorem exists_norm_frameDeriv_le [FiniteDimensional ℝ W] (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    {L : Set M} (hL : IsCompact L) : ∃ B : ℝ≥0, ∀ i, ∀ x ∈ L, ‖frameDeriv T.frame i e x‖ ≤ B := by
  let f : W ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W)) := toEuclidean
  have hs : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin (finrank ℝ W))) ∞ (f ∘ e) :=
    f.contDiff.contMDiff.comp he
  obtain ⟨B, hB⟩ := ((MetricBundle.isSmooth_trivial (T := T)).2 hs).exists_norm_deriv_le hL
  let f' : EuclideanSpace ℝ (Fin (finrank ℝ W)) →L[ℝ] W := f.symm
  refine ⟨(‖f'‖ * B).toNNReal, fun i x hx => ?_⟩
  have h1 := hB x hx i
  rw [MetricBundle.deriv_trivial] at h1
  have h2 : frameDeriv T.frame i (f ∘ e) x = f (frameDeriv T.frame i e x) :=
    frameDeriv_clm_apply T.frame i (f : W →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W)))
      (he.mdifferentiableAt (by simp))
  rw [h2] at h1
  have h3 := f'.le_opNorm (f (frameDeriv T.frame i e x))
  rw [ContinuousLinearEquiv.coe_coe, f.symm_apply_apply] at h3
  exact (h3.trans (mul_le_mul_of_nonneg_left h1 (norm_nonneg _))).trans (Real.le_coe_toNNReal _)

end MetricFrame

/-- **Thin sets from covers**: let a smooth map of a manifold of dimension `n ≥ 2` to a normed space
be an immersion of a compact part, which contains all points with values close to those of a closed
set.  The set is thin if its image lies in about `r ^ (2 - n)` balls of radius `r`, for every small
`r`. -/
theorem isThin_of_cover_of_isCompact [FiniteDimensional ℝ W] {T : MetricFrame I M n} (hn : 2 ≤ n)
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) {L : Set M} (hL : IsCompact L)
    (hd : ∀ x ∈ L, Function.Injective (mfderiv I 𝓘(ℝ, W) e x)) {S : Set M} (hS : IsClosed S) {δ : ℝ}
    (hδ : 0 < δ) (hSL : ∀ x ∈ S, e ⁻¹' ball (e x) δ ⊆ L) {C : ℝ}
    (h : ∀ r ∈ Ioc (0 : ℝ) 1, ∃ s : Finset W, s.card * r ^ (n - 2) ≤ C ∧
      ∀ x ∈ S, ∃ p ∈ s, ‖e x - p‖ ≤ r) :
    IsThin T S := by
  classical
  obtain ⟨K, hK⟩ := exists_cutoff_balls W
  obtain ⟨A, hA⟩ := T.exists_volume_inter_preimage_ball_le he hL hd
  obtain ⟨B, hB⟩ := T.exists_norm_frameDeriv_le he hL
  obtain ⟨m, hm⟩ := exists_card_le_of_separated W 8
  -- few small balls have a small volume
  have hvol : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ t : Finset W, t.card * r ^ (n - 2) ≤ C →
      (∀ p ∈ t, e ⁻¹' ball p (9 * r) ⊆ L) → ∑ p ∈ t, T.volume (e ⁻¹' ball p (9 * r)) ≤
        A * 9 ^ n * ENNReal.ofReal C * ENNReal.ofReal r ^ 2 := fun r hr t ht htL => by
    have h3 : (t.card : ℝ≥0∞) * ENNReal.ofReal r ^ (n - 2) ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow hr.1.le,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ht
    have h4 : ENNReal.ofReal r ^ n = ENNReal.ofReal r ^ (n - 2) * ENNReal.ofReal r ^ 2 := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    refine (Finset.sum_le_sum fun p hp => (inter_eq_self_of_subset_right (htL p hp)) ▸
      hA p _ (by linarith [hr.1])).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    calc t.card * (A * ENNReal.ofReal (9 * r) ^ n)
        = A * 9 ^ n * (t.card * ENNReal.ofReal r ^ n) := by
          rw [ENNReal.ofReal_mul (by norm_num), mul_pow, ENNReal.ofReal_ofNat]
          ring
      _ = A * 9 ^ n * (t.card * ENNReal.ofReal r ^ (n - 2)) * ENNReal.ofReal r ^ 2 := by
          rw [h4]
          ring
      _ ≤ _ := by gcongr
  refine ⟨hS, (ENNReal.ofReal ((K / 2 * B) ^ 2 * m) * (A * 9 ^ n * ENNReal.ofReal C)).toNNReal,
    fun ε hε => ?_⟩
  obtain ⟨r, hr, hrδ, hrD⟩ : ∃ r ∈ Ioc (0 : ℝ) 1, 10 * r ≤ δ ∧
      A * 9 ^ n * ENNReal.ofReal C * ENNReal.ofReal r ^ 2 ≤ ε := by
    have h1 : Tendsto (fun r => A * 9 ^ n * ENNReal.ofReal C * ENNReal.ofReal r ^ 2) (𝓝[>] 0)
        (𝓝 (A * 9 ^ n * ENNReal.ofReal C * 0)) :=
      ENNReal.Tendsto.const_mul ((((ENNReal.continuous_pow 2).comp
        ENNReal.continuous_ofReal).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds)
        (Or.inr (by finiteness))
    rw [mul_zero] at h1
    obtain ⟨r, hr1, hr2⟩ := ((h1.eventually_lt_const hε).and
      (Ioc_mem_nhdsGT (lt_min zero_lt_one (by positivity : 0 < δ / 10)))).exists
    exact ⟨r, ⟨hr2.1, hr2.2.trans (min_le_left _ _)⟩,
      by linarith [hr2.2.trans (min_le_right _ _)], hr1.le⟩
  obtain ⟨s, hs, hsS⟩ := h r hr
  obtain ⟨t, hts, hsep, hst⟩ := exists_separated_subset hr.1.le
    (s.filter fun p => ∃ x ∈ S, ‖e x - p‖ ≤ r)
  have ht : t.card * r ^ (n - 2) ≤ C := le_trans (by
    have := Finset.card_le_card (hts.trans (Finset.filter_subset _ s))
    have := hr.1
    gcongr) hs
  have htL : ∀ p ∈ t, e ⁻¹' ball p (9 * r) ⊆ L := fun p hp y hy => by
    obtain ⟨x, hx, hxp⟩ := (Finset.mem_filter.1 (hts hp)).2
    refine hSL x hx (mem_ball_iff_norm.2 ?_)
    have h1 := norm_sub_le_norm_sub_add_norm_sub (e y) p (e x)
    rw [norm_sub_rev p] at h1
    linarith [mem_ball_iff_norm.1 hy]
  obtain ⟨g, hg, hg1, hg0, hgn, hgd⟩ := hK (2 * r) (by linarith [hr.1]) t
  refine ⟨g ∘ e, hg.contMDiff.comp he, fun x => hg1 (e x), ?_, ?_, fun i => ?_⟩
  · refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    obtain ⟨p, hp, hxp⟩ := hsS x hx
    obtain ⟨q, hq, hpq⟩ := hst p (Finset.mem_filter.2 ⟨hp, x, hx, hxp⟩)
    have h1 : x ∈ e ⁻¹' ball q (2 * (2 * r)) := mem_ball_iff_norm.2 <|
      (norm_sub_le_norm_sub_add_norm_sub (e x) p q).trans_lt (by linarith [hr.1])
    filter_upwards [(isOpen_ball.preimage he.continuous).mem_nhds h1] with y hy
    exact hg0 q hq _ hy
  · have h1 : tsupport (fun x => 1 - g (e x)) ⊆ ⋃ p ∈ t, e ⁻¹' closedBall p (8 * r) := by
      refine closure_minimal (fun x hx => ?_) (t.finite_toSet.isClosed_biUnion fun p _ =>
        isClosed_closedBall.preimage he.continuous)
      by_contra h2
      simp only [mem_iUnion, not_exists] at h2
      refine hx (norm_le_zero_iff.1 ((hgn (e x)).trans_eq (Finset.sum_eq_zero fun p hp =>
        indicator_of_notMem (fun h3 => h2 p hp ?_) _)))
      exact ball_subset_closedBall (by convert! h3 using 2; ring)
    refine (measure_mono (h1.trans (iUnion₂_mono fun p _ => preimage_mono
      (closedBall_subset_ball (by linarith [hr.1] : 8 * r < 9 * r))))).trans ?_
    exact (measure_biUnion_finset_le _ _).trans ((hvol r hr t ht htL).trans hrD)
  · have h8 : 4 * (2 * r) = 8 * r := by ring
    rw [h8] at hgd
    have hB0 : ∀ x, ∑ p ∈ t, (ball p (8 * r)).indicator (1 : W → ℝ) (e x) =
        (t.filter fun p => e x ∈ ball p (8 * r)).card := fun x => by
      simp [indicator_apply, Finset.sum_boole]
    have hB1 : ∀ x, ((t.filter fun p => e x ∈ ball p (8 * r)).card : ℝ) ≤ m := fun x => by
      refine Nat.cast_le.2 (hm r hr.1 _ (e x) (fun p hp => ?_) fun p hp q hq => ?_)
      · exact mem_ball_comm.1 (Finset.mem_filter.1 hp).2
      · exact hsep p (Finset.mem_filter.1 hp).1 q (Finset.mem_filter.1 hq).1
    set c : ℝ := (K / (2 * r) * B) ^ 2 * m
    have h1 : ∀ x, ‖frameDeriv T.frame i (g ∘ e) x‖ₑ ^ 2 ≤
        ENNReal.ofReal c * ∑ p ∈ t, (e ⁻¹' ball p (8 * r)).indicator 1 x := fun x => by
      have h3 : frameDeriv T.frame i (g ∘ e) x =
          fderiv ℝ g (e x) (frameDeriv T.frame i e x) := by
        rw [← mfderiv_eq_fderiv]
        exact DFunLike.congr_fun (mfderiv_comp x (hg.contMDiff.mdifferentiableAt (by simp))
          (he.mdifferentiableAt (by simp))) _
      set N : ℕ := (t.filter fun p => e x ∈ ball p (8 * r)).card
      have h4 : ‖frameDeriv T.frame i (g ∘ e) x‖ ≤ K / (2 * r) * B * N := by
        have h5 : ‖fderiv ℝ g (e x)‖ ≤ K / (2 * r) * N := (hgd (e x)).trans_eq (by rw [hB0])
        rcases Nat.eq_zero_or_pos N with h6 | h6
        · rw [h3, norm_le_zero_iff.1 (h5.trans_eq (by rw [h6, Nat.cast_zero, mul_zero]))]
          simp [h6]
        · obtain ⟨p, hp⟩ := Finset.card_pos.1 h6
          have h7 : x ∈ L := htL p (Finset.mem_filter.1 hp).1
            (ball_subset_ball (by linarith [hr.1]) (Finset.mem_filter.1 hp).2)
          rw [h3, mul_right_comm]
          exact (fderiv ℝ g (e x)).le_of_opNorm_le_of_le h5 (hB i x h7)
      have h5 : ‖frameDeriv T.frame i (g ∘ e) x‖ ^ 2 ≤ c * N := by
        refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
        rw [mul_pow, sq (N : ℝ), ← mul_assoc, mul_assoc _ (m : ℝ), mul_comm (m : ℝ), ← mul_assoc]
        gcongr
        exact_mod_cast hB1 x
      have h6 : ∑ p ∈ t, (e ⁻¹' ball p (8 * r)).indicator (1 : M → ℝ≥0∞) x = N := by
        simp [indicator_apply, Finset.sum_boole, N]
      rw [h6, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h5
    have h2 : ∀ p, MeasurableSet (e ⁻¹' ball p (8 * r)) := fun p =>
      (isOpen_ball.preimage he.continuous).measurableSet
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul _ (Finset.measurable_fun_sum _ fun p _ =>
      measurable_one.indicator (h2 p)), lintegral_finsetSum _ fun p _ =>
      measurable_one.indicator (h2 p), ENNReal.coe_toNNReal (by finiteness)]
    simp only [lintegral_indicator_one (h2 _)]
    refine (mul_le_mul_right ((Finset.sum_le_sum fun p _ => measure_mono (preimage_mono
      (ball_subset_ball (by linarith [hr.1] : 8 * r ≤ 9 * r)))).trans
        (hvol r hr t ht htL)) _).trans_eq ?_
    have h3 : ENNReal.ofReal c * ENNReal.ofReal r ^ 2 = ENNReal.ofReal ((K / 2 * B) ^ 2 * m) := by
      rw [← ENNReal.ofReal_pow hr.1.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have := hr.1.ne'
      simp only [c]
      field_simp
    rw [← h3]
    ring

/-- A closed subset of a closed manifold of dimension at least three, immersed in a normed space, is
thin if it lies in about `1 / r` balls of radius `r` for every small `r`. -/
theorem isThin_of_cover [CompactSpace M] [FiniteDimensional ℝ W] {T : MetricFrame I M n}
    (hn : 3 ≤ n) (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hd : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, W) e x)) {S : Set M} (hS : IsClosed S) {C : ℝ}
    (h : ∀ r ∈ Ioc (0 : ℝ) 1, ∃ s : Finset W, s.card * r ≤ C ∧ ∀ x ∈ S, ∃ p ∈ s, ‖e x - p‖ ≤ r) :
    IsThin T S :=
  isThin_of_cover_of_isCompact (by lia) he isCompact_univ (fun x _ => hd x) hS one_pos
    (fun _ _ => subset_univ _) fun r hr => (h r hr).imp fun s hs =>
      ⟨le_trans (by gcongr; exact pow_le_of_le_one hr.1.le hr.2 (by lia)) hs.1, hs.2⟩

end FurtherProofs.InstantonKnot

end
