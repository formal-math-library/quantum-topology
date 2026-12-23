/-
Patches of families of connections near a point.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartPatch
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Rellich
import Canon.Lemmas.FurtherProofs.PropertyP.Sobolev.Piece

/-!
# Patches at points

A family of connections whose energy does not concentrate at a point has gauges near this point in
which the connections are close to each other. If the self-dual curvature is bounded near the
point, they can be made as close as one likes on a fixed neighbourhood, by the lemmas of Rellich
and Morrey. If it is bounded only off the point, the neighbourhood depends on how close they have
to be, and the gauges are tame off a smaller closed set.

## Main results

* `FurtherProofs.PropertyP.exists_isPatch_of_bounded`: patches at points near which the self-dual
  curvature is bounded.
* `FurtherProofs.PropertyP.exists_isPatch_of_isolated`: patches at isolated points.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- Functions with small energy on a ball are small in `L²` and `L⁴` on a smaller one. -/
theorem exists_eLpNorm_half_ball_le (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    ∃ S : ℝ, 0 < S ∧ ∀ (a : E₄ → V) (R δ : ℝ), 0 < R → R ≤ 1 → ContDiffOn ℝ ∞ a (ball 0 R) →
      IntegrableOn (fun x => ‖a x‖ ^ 2) (ball 0 R) → IntegrableOn (gradSq a) (ball 0 R) →
      ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖a x‖ ^ 2 + gradSq a x) ≤ δ → ∀ k ∈ ({2, 4} : Set ℝ≥0∞),
        eLpNorm a k (volume.restrict (ball 0 (R / 2))) ≤ ENNReal.ofReal (√(S * δ)) := by
  obtain ⟨S, hS, hSle⟩ := exists_integral_pow_four_ball_le V (one_half_pos (α := ℝ)) one_half_lt_one
  refine ⟨S + 1, by positivity, fun a R δ hR hR1 ha hi hg hδ k hk => ?_⟩
  have h0 : 0 ≤ ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖a x‖ ^ 2 + gradSq a x) :=
    integral_nonneg fun x => add_nonneg (by positivity) (gradSq_nonneg a x)
  have hδ0 : 0 ≤ δ := h0.trans hδ
  have hb : ball (0 : E₄) (R / 2) ⊆ ball 0 R := ball_subset_ball (by linarith)
  rcases hk with rfl | rfl
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    have h1 := eLpNorm_pow_eq_lintegral a (volume.restrict (ball (0 : E₄) (R / 2))) 2
    rw [Nat.cast_ofNat] at h1
    rw [h1, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    calc ∫⁻ x in ball 0 (R / 2), ‖a x‖ₑ ^ 2 ≤ ∫⁻ x in ball 0 R, ‖a x‖ₑ ^ 2 := lintegral_mono_set hb
      _ = ENNReal.ofReal (∫ x in ball 0 R, ‖a x‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y => sq_nonneg _)]
          refine lintegral_congr fun y => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          refine (integral_mono hi ((hi.const_mul _).add hg) fun x => ?_).trans
            (hδ.trans (le_mul_of_one_le_left hδ0 (by linarith)))
          have h2 : 1 ≤ (R ^ 2)⁻¹ := (one_le_inv₀ (by positivity)).2 (pow_le_one₀ hR.le hR1)
          have h3 := gradSq_nonneg a x
          have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖a x‖)
          simp only [Pi.add_apply]
          linarith
  · refine (ENNReal.pow_le_pow_left_iff four_ne_zero).1 ?_
    have h1 := eLpNorm_pow_eq_lintegral a (volume.restrict (ball (0 : E₄) (R / 2))) 4
    rw [Nat.cast_ofNat] at h1
    have h4 : √((S + 1) * δ) ^ 4 = ((S + 1) * δ) ^ 2 := by
      calc √((S + 1) * δ) ^ 4 = (√((S + 1) * δ) ^ 2) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]
    rw [h1, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), h4]
    have h2 : IntegrableOn (fun x => ‖a x‖ ^ 4) (ball 0 (R / 2)) :=
      (((ha.continuousOn.mono (closedBall_subset_ball (half_lt_self hR))).norm.pow
        4).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
    have h3 := hSle a 0 R hR ha hi hg
    rw [one_div_mul_eq_div] at h3
    calc ∫⁻ x in ball 0 (R / 2), ‖a x‖ₑ ^ 4
        = ENNReal.ofReal (∫ x in ball 0 (R / 2), ‖a x‖ ^ 4) := by
          rw [ofReal_integral_eq_lintegral_ofReal h2 (ae_of_all _ fun y => by positivity)]
          refine lintegral_congr fun y => ?_
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal (h3.trans ?_)
          gcongr
          linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [Fintype G] [MulAction G M] {q : G → ℍ[ℝ]}
  {κ : Type*} {A : κ → Fin 4 → M → ℍ[ℝ]} {x : M}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [Fintype G] in
/-- A patch with a larger error. -/
theorem IsPatch.mono {l : Filter κ} {F : κ → M → ℍ[ℝ]} {U Z Z' : Set M} {ε ε' : ℝ≥0∞}
    (h : IsPatch he q l A F U Z ε) (hZ : Z ⊆ Z') (hε : ε ≤ ε') : IsPatch he q l A F U Z' ε' :=
  { h with
    isTame := fun x hx => h.isTame x ⟨hx.1, fun hxZ => hx.2 (hZ hxZ)⟩
    exists_eLpNorm_le := by
      obtain ⟨s, hs, hs'⟩ := h.exists_eLpNorm_le
      exact ⟨s, hs, fun m hm n hn k hk => (hs' m hm n hn k hk).trans hε⟩
    exists_enorm_le := by
      obtain ⟨K, hK, s, hs, hs'⟩ := h.exists_enorm_le
      exact ⟨K, hK, s, hs, fun m hm n hn x hx => (hs' m hm n hn x hx).trans hε⟩ }

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] in
/-- Local bounds along a filter give bounds on compact sets. -/
theorem exists_forall_norm_le_of_isCompact {X V : Type*} [TopologicalSpace X] [Norm V] {ι : Type*}
    {l : Filter κ} {f : κ → ι → X → V} {K : Set X} (hK : IsCompact K)
    (h : ∀ x ∈ K, ∃ Λ : ℝ, ∃ U ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ U, ∀ i, ‖f n i y‖ ≤ Λ) :
    ∃ Λ : ℝ, ∀ᶠ n in l, ∀ y ∈ K, ∀ i, ‖f n i y‖ ≤ Λ := by
  refine hK.induction_on (p := fun s => ∃ Λ : ℝ, ∀ᶠ n in l, ∀ y ∈ s, ∀ i, ‖f n i y‖ ≤ Λ)
    ⟨0, by simp⟩ (fun s t hst ⟨Λ, ht⟩ => ⟨Λ, ht.mono fun n hn y hy => hn y (hst hy)⟩)
    (fun s t ⟨Λ, hs⟩ ⟨Λ', ht⟩ => ⟨max Λ Λ', ?_⟩) fun x hx => ?_
  · filter_upwards [hs, ht] with n hn hn' y hy i
    rcases hy with hy | hy
    · exact (hn y hy i).trans (le_max_left _ _)
    · exact (hn' y hy i).trans (le_max_right _ _)
  · obtain ⟨Λ, U, hU, hn⟩ := h x hx
    exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, Λ, hn⟩

/-- **Patches at points without concentration**, where the self-dual curvature is bounded. -/
theorem exists_isPatch_of_bounded {l : Ultrafilter κ} (ht : IsTwist e q)
    (hA : ∀ n, IsConnection I q (A n))
    (hE : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε)
    (hF : ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i, ‖selfDualCurvature he (A n) i y‖ ≤ Λ)
    {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ (F : κ → M → ℍ[ℝ]) (U : Set M), x ∈ U ∧ U ⊆ ⋃ g : G, (fun y => g • y) '' N ∧
      ∀ ε : ℝ≥0∞, 0 < ε → IsPatch he q l A F U ∅ ε := by
  obtain ⟨θ₀, ε₀, C, hθ₀, hθ₀', hε₀, hC, hgauge⟩ := exists_chart_gauge he one_half_pos
  obtain ⟨V₁, hV₁, hE⟩ := hE ε₀ hε₀
  obtain ⟨Λ, V₂, hV₂, hF⟩ := hF
  obtain ⟨V, hVs, hVo, hxV, hV⟩ := exists_disjoint_translates ht (inter_mem hN (inter_mem hV₁ hV₂))
  obtain ⟨p, r, R₀, hp, hpx, hpV⟩ := exists_isFrameChart he x (hVo.mem_nhds hxV) hθ₀
  set R := R₀ / 2 with hR
  have hR0 : 0 < R := half_pos hp.pos
  obtain ⟨K, hK, hK'⟩ := hgauge p r R₀ R Λ hp hR0 (half_lt_self hp.pos)
  have hbR : ball (0 : E₄) R ⊆ ball 0 R₀ := ball_subset_ball (half_le_self hp.pos.le)
  have hbV : ∀ y ∈ ball (0 : E₄) R, p y ∈ V := fun y hy => hpV (mem_image_of_mem p (hbR hy))
  set a : (E₄ → ℍ[ℝ]) → κ → E₄ → FormSpace := fun u n y =>
    components (gaugeForm u (formPullback he p (A n)) y)
  -- the gauges
  have h1 : ∀ᶠ n in l, ∃ u : E₄ → ℍ[ℝ], (ContDiff ℝ ∞ u ∧ ∀ x, ‖u x‖ = 1) ∧
      ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖a u n x‖ ^ 2 + gradSq (a u n) x) ≤ C * ε₀ ∧
        IsMorreyGauge (formPullback he p (A n)) (ball 0 (R / 2)) K u ∧
          ∫⁻ x in ball 0 (R / 4), ‖a u n x‖ₑ ^ 5 ≤ ENNReal.ofReal K := by
    filter_upwards [hE, hF] with n hn hn'
    obtain ⟨u, hu, hu1, h2, h3⟩ := hK' (A n) (fun i => (hA n i).1) (fun i => (hA n i).2.1) ε₀
      ⟨hε₀.le, le_rfl⟩ ((lintegral_mono_set (by
        rintro _ ⟨y, hy, rfl⟩
        exact (hVs (hbV y hy)).2.1)).trans hn)
    have h4 : 2 * (1 / 2 : ℝ) * R = R := by ring
    rw [h4] at h3
    obtain ⟨h5, h6⟩ := h3 0 le_rfl fun y hy i => hn' _ (hVs (hbV y hy)).2.2 i
    refine ⟨u, ⟨hu, hu1⟩, h2, ?_, ?_⟩
    · rwa [one_div_mul_eq_div] at h5
    · rwa [one_div_mul_eq_div, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h6
  obtain ⟨u, hu⟩ := h1.choice
  have hR4 : 0 < R / 4 := by positivity
  have hb4 : ball (0 : E₄) (R / 4) ⊆ ball 0 R := ball_subset_ball (by linarith)
  obtain ⟨F, -, hFp⟩ := hp.exists_isPatch (l := (l : Filter κ)) (hθ₀'.trans (by norm_num)) ht hA hR4
    (by linarith [hp.pos]) (fun g y hy hgy => hV g y
      (hpV (image_mono (hb4.trans hbR) hy)) (hpV (image_mono (hb4.trans hbR) hgy)))
    (hu.mono fun n hn => hn.1) (Z₀ := ∅) fun y hy => ⟨R / 4, K, hR4, hK, hu.mono fun n hn =>
      hn.2.2.1.mono (ball_subset_ball' (by
        have := mem_ball.1 hy.1
        linarith))⟩
  refine ⟨F, ⋃ g : G, (fun x => g • x) '' (p '' ball 0 (R / 4)),
    mem_iUnion.2 ⟨1, x, ⟨0, mem_ball_self hR4, hpx⟩, one_smul G x⟩,
    iUnion_mono fun g => image_mono (image_subset_iff.2 fun y hy => (hVs (hbV y (hb4 hy))).1),
    fun ε hε => ?_⟩
  -- the forms are close to each other
  have hbd : ∀ᶠ n in l, ContDiffOn ℝ 1 (a (u n) n) (ball 0 R) ∧
      IntegrableOn (fun x => ‖a (u n) n x‖ ^ 2) (ball 0 R) ∧
        IntegrableOn (gradSq (a (u n) n)) (ball 0 R) ∧
          ∫ x in ball 0 R, (‖a (u n) n x‖ ^ 2 + gradSq (a (u n) n) x) ≤
            (R ^ 2 + 1) * (C * ε₀) := hu.mono fun n hn => by
    have h2 := hp.contDiffOn_components (half_lt_self hp.pos) (fun i => (hA n i).1) hn.1.1 hn.1.2
    have h3 : IntegrableOn (fun x => ‖a (u n) n x‖ ^ 2) (ball 0 R) :=
      ((h2.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    have h4 : IntegrableOn (gradSq (a (u n) n)) (ball 0 R) :=
      integrableOn_gradSq hR0 (h2.of_le (by simp))
    exact ⟨(h2.mono ball_subset_closedBall).of_le (by simp), h3, h4,
      (integral_sq_add_gradSq_le hR0 h3 h4).trans (by gcongr; exact hn.2.1)⟩
  have hc0 : (Fintype.card G : ℝ≥0∞) * 4 ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (by norm_num)
  have hct : (Fintype.card G : ℝ≥0∞) * 4 ≠ ⊤ := ENNReal.mul_ne_top (by simp) (by norm_num)
  obtain ⟨s, hs, hsε⟩ := exists_forall_eLpNorm_four_le (l := l) (a := fun n => a (u n) n)
    hR0 hbd ENNReal.ofReal_ne_top
    (hu.mono fun n hn => hn.2.2.2) (ENNReal.div_pos hε.ne' hct)
  · refine (hFp (ε / (Fintype.card G * 4)) ⟨s, hs, fun m hm n hn k hk => ?_⟩).mono (by simp) ?_
    · rcases hk with rfl | rfl
      · exact (hsε m hm n hn).1
      · exact (hsε m hm n hn).2
    · rw [← mul_assoc]
      exact ENNReal.mul_div_le

/-- **Patches at isolated points** without concentration, where the self-dual curvature need not be
bounded. -/
theorem exists_isPatch_of_isolated {l : Filter κ} [l.NeBot] (ht : IsTwist e q)
    (hA : ∀ n, IsConnection I q (A n))
    (hE : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (energyDensity he (A n) y) ∂frameVolume e ≤ ENNReal.ofReal ε)
    {N : Set M} (hN : N ∈ 𝓝 x) (hF : ∀ y ∈ N, y ≠ x → ∃ Λ : ℝ, ∃ V ∈ 𝓝 y, ∀ᶠ n in l, ∀ z ∈ V,
      ∀ i, ‖selfDualCurvature he (A n) i z‖ ≤ Λ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (F : κ → M → ℍ[ℝ]) (U Z : Set M), x ∈ U ∧ U ⊆ ⋃ g : G, (fun y => g • y) '' N ∧
      IsClosed Z ∧ Z ⊆ U ∧ IsPatch he q l A F U Z ε := by
  obtain ⟨θ₀, ε₀, C, hθ₀, hθ₀', hε₀, hC, hgauge⟩ :=
    exists_chart_gauge he (show (0 : ℝ) < 1 / 16 by norm_num)
  obtain ⟨S, hS, hSle⟩ := exists_eLpNorm_half_ball_le FormSpace
  obtain ⟨η, hη0, hη⟩ := ENNReal.exists_nnreal_pos_mul_lt (b := ε) (show
    (Fintype.card G : ℝ≥0∞) * 8 ≠ ⊤ from ENNReal.mul_ne_top (by simp) (by norm_num)) hε.ne'
  set δ := min ε₀ ((η : ℝ) ^ 2 / (S * C)) with hδ
  have hδ0 : 0 < δ := lt_min hε₀ (by positivity)
  have hδη : √(S * (C * δ)) ≤ η := by
    refine Real.sqrt_le_iff.2 ⟨η.2, ?_⟩
    have h1 := min_le_right ε₀ ((η : ℝ) ^ 2 / (S * C))
    rw [← hδ, le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨V₁, hV₁, hE⟩ := hE δ hδ0
  obtain ⟨V, hVs, hVo, hxV, hV⟩ := exists_disjoint_translates ht (inter_mem hN hV₁)
  obtain ⟨p, r, R₀, hp, hpx, hpV⟩ := exists_isFrameChart he x (hVo.mem_nhds hxV) hθ₀
  set R := min (R₀ / 2) 1 with hR
  have hR0 : 0 < R := lt_min (half_pos hp.pos) one_pos
  have hR1 : R ≤ 1 := min_le_right _ _
  have hRR : R < R₀ := (min_le_left _ _).trans_lt (half_lt_self hp.pos)
  have hbR : closedBall (0 : E₄) R ⊆ ball 0 R₀ := closedBall_subset_ball hRR
  have hbV : ∀ y ∈ closedBall (0 : E₄) R, p y ∈ V := fun y hy => hpV (mem_image_of_mem p (hbR hy))
  -- the self-dual curvature is bounded on an annulus
  have hK : IsCompact (p '' (closedBall (0 : E₄) R \ ball 0 (R / 8))) :=
    ((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
      (hp.contMDiffOn.continuousOn.mono (sdiff_subset.trans hbR))
  obtain ⟨Λ, hΛ⟩ := exists_forall_norm_le_of_isCompact (l := l)
    (f := fun n => selfDualCurvature he (A n)) hK (by
      rintro _ ⟨y, hy, rfl⟩
      refine hF _ (hVs (hbV y hy.1)).1 fun hyx => hy.2 ?_
      have h1 := hp.left_inv y (hbR hy.1)
      rw [hyx, ← hpx, hp.left_inv 0 (mem_ball_self hp.pos)] at h1
      rw [← h1]
      exact mem_ball_self (by positivity))
  obtain ⟨K, hK, hK'⟩ := hgauge p r R₀ R Λ hp hR0 hRR
  set a : (E₄ → ℍ[ℝ]) → κ → E₄ → FormSpace := fun u n y =>
    components (gaugeForm u (formPullback he p (A n)) y)
  -- the gauges
  have h1 : ∀ᶠ n in l, ∃ u : E₄ → ℍ[ℝ], (ContDiff ℝ ∞ u ∧ ∀ x, ‖u x‖ = 1) ∧
      ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖a u n x‖ ^ 2 + gradSq (a u n) x) ≤ C * δ ∧
        ∀ y ∈ ball 0 (R / 2) \ closedBall 0 (R / 4),
          IsMorreyGauge (formPullback he p (A n)) (ball y (R / 16)) K u := by
    filter_upwards [hE, hΛ] with n hn hn'
    obtain ⟨u, hu, hu1, h2, h3⟩ := hK' (A n) (fun i => (hA n i).1) (fun i => (hA n i).2.1) δ
      ⟨hδ0.le, min_le_left _ _⟩ ((lintegral_mono_set (by
        rintro _ ⟨y, hy, rfl⟩
        exact (hVs (hbV y (ball_subset_closedBall hy))).2)).trans hn)
    refine ⟨u, ⟨hu, hu1⟩, h2, fun y hy => ?_⟩
    have h4 := mem_ball_zero_iff.1 hy.1
    have h5 : R / 4 < ‖y‖ := by simpa using hy.2
    have h6 : ∀ z ∈ ball y (2 * (1 / 16) * R), ‖z - y‖ < R / 8 := fun z hz => by
      rw [mem_ball_iff_norm] at hz
      linarith
    have h7 : ball y (2 * (1 / 16) * R) ⊆ ball 0 R := fun z hz => by
      rw [mem_ball_zero_iff]
      linarith [h6 z hz, norm_le_norm_add_norm_sub' z y]
    have h8 := (h3 y h7 fun z hz i => hn' _ ⟨z, ⟨ball_subset_closedBall (h7 hz), fun hz' => ?_⟩,
      rfl⟩ i).1
    · rwa [one_div_mul_eq_div] at h8
    · rw [mem_ball_zero_iff] at hz'
      linarith [h6 z hz, norm_le_norm_add_norm_sub z y]
  obtain ⟨u, hu⟩ := h1.choice
  have hb2 : ball (0 : E₄) (R / 2) ⊆ closedBall 0 R :=
    (ball_subset_ball (half_le_self hR0.le)).trans ball_subset_closedBall
  obtain ⟨F, -, hFp⟩ := hp.exists_isPatch (l := l) (hθ₀'.trans (by norm_num)) ht hA (half_pos hR0)
    ((half_lt_self hR0).trans hRR) (fun g y hy hgy => hV g y
      (hpV (image_mono (hb2.trans hbR) hy)) (hpV (image_mono (hb2.trans hbR) hgy)))
    (hu.mono fun n hn => hn.1) (Z₀ := closedBall 0 (R / 4)) fun y hy => ⟨R / 16, K, by positivity,
      hK, hu.mono fun n hn => hn.2.2 y hy⟩
  have hcl : closedBall (0 : E₄) (R / 4) ⊆ ball 0 (R / 2) := closedBall_subset_ball (by linarith)
  refine ⟨F, ⋃ g : G, (fun x => g • x) '' (p '' ball 0 (R / 2)),
    ⋃ g : G, (fun x => g • x) '' (p '' closedBall 0 (R / 4)),
    mem_iUnion.2 ⟨1, x, ⟨0, mem_ball_self (half_pos hR0), hpx⟩, one_smul G x⟩,
    iUnion_mono fun g => image_mono (image_subset_iff.2 fun y hy => (hVs (hbV y (hb2 hy))).1),
    (isCompact_iUnion fun g => ?_).isClosed, iUnion_mono fun g => image_mono (image_mono hcl), ?_⟩
  · exact ((isCompact_closedBall _ _).image_of_continuousOn (hp.contMDiffOn.continuousOn.mono
      (hcl.trans (hb2.trans hbR)))).image (ht.contMDiff_smul g).continuous
  · refine (hFp (2 * η) ⟨_, hu, fun m hm n hn k hk => ?_⟩).mono le_rfl ?_
    · have h2 : ∀ j ∈ {n | (ContDiff ℝ ∞ (u n) ∧ ∀ x, ‖u n x‖ = 1) ∧
          ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖a (u n) n x‖ ^ 2 + gradSq (a (u n) n) x) ≤ C * δ ∧
            ∀ y ∈ ball 0 (R / 2) \ closedBall 0 (R / 4),
              IsMorreyGauge (formPullback he p (A n)) (ball y (R / 16)) K (u n)},
          AEStronglyMeasurable (a (u j) j) (volume.restrict (ball 0 (R / 2))) ∧
            eLpNorm (a (u j) j) k (volume.restrict (ball 0 (R / 2))) ≤ η := fun j hj => by
        have h3 := hp.contDiffOn_components hRR (fun i => (hA j i).1) hj.1.1 hj.1.2
        refine ⟨(h3.continuousOn.mono hb2).aestronglyMeasurable measurableSet_ball, ?_⟩
        refine (hSle (a (u j) j) R (C * δ) hR0 hR1 (h3.mono ball_subset_closedBall)
          (((h3.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
            ball_subset_closedBall) (integrableOn_gradSq hR0 (h3.of_le (by simp))) hj.2.1 k
              hk).trans ?_
        exact (ENNReal.ofReal_le_ofReal hδη).trans_eq ENNReal.ofReal_coe_nnreal
      have hk1 : 1 ≤ k := by
        rcases hk with rfl | rfl <;> norm_num
      exact (eLpNorm_sub_le (h2 m hm).1 (h2 n hn).1 hk1).trans
        ((add_le_add (h2 m hm).2 (h2 n hn).2).trans_eq (two_mul _).symm)
    · refine le_trans (le_of_eq ?_) hη.le
      ring

end FurtherProofs.PropertyP
