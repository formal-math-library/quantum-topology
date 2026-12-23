/-
Patches of families of connections near a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.ChartPatch
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.PointPatch

/-!
# Patches at points

A family of connections whose energy does not concentrate at a point has gauges near this point in
which the connections are close to each other.  If the self-dual curvature is bounded near the
point, they can be made as close as one likes on a fixed neighbourhood, by the lemmas of Rellich and
Morrey.  If it is bounded only off the point, the neighbourhood depends on how close they have to
be, and the gauges are tame off a smaller closed set.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isPatch_of_bounded`: patches at points near
  which the self-dual curvature is bounded.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isPatch_of_isolated`: patches at isolated
  points.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

open PropertyP PropertyP.Local

/-- The model space. -/
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {k : T.Index}

/-- The self-dual curvature in a gauge is bounded by that of the connection. -/
theorem norm_selfDualCurvature_localForm_le {A : M → FormSpace} (hA : F.IsConnection A)
    {x : T.piece k} {Λ : ℝ} (h : ∀ i, ‖F.selfDualCurvature A i x‖ ≤ Λ) (i : Fin 3) :
    ‖PropertyP.selfDualCurvature (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i x‖ ≤
      2 * Λ := by
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (h 0)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  refine (Finset.single_le_sum (f := fun i => ‖PropertyP.selfDualCurvature
    (T.isLocalFrameOn_gaugeFrame k) (F.localForm k A) i x‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans ?_
  rw [sum_norm_selfDualCurvature_localForm_sq hA]
  refine (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2).trans ?_
  simp
  nlinarith

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {κ : Type*} {A : κ → M → FormSpace} {x : M}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- A patch with a larger error. -/
theorem IsPatch.mono {l : Filter κ} {u : κ → M → ℍ[ℝ]} {U Z : Set M} {ε ε' : ℝ≥0∞}
    (h : F.IsPatch l A u U Z ε) (hε : ε ≤ ε') : F.IsPatch l A u U Z ε' :=
  { h with
    exists_eLpNorm_le := by
      obtain ⟨s, hs, hs'⟩ := h.exists_eLpNorm_le
      exact ⟨s, hs, fun m hm n hn k hk => (hs' m hm n hn k hk).trans hε⟩
    exists_enorm_le := by
      obtain ⟨K, hK, s, hs, hs'⟩ := h.exists_enorm_le
      exact ⟨K, hK, s, hs, fun m hm n hn x hx => (hs' m hm n hn x hx).trans hε⟩ }

/-- **Patches at points without concentration**, near which the self-dual curvature is bounded. -/
theorem exists_isPatch_of_bounded {l : Ultrafilter κ} (hA : ∀ n, F.IsConnection (A n))
    (hE : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hF : ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i, ‖F.selfDualCurvature (A n) i y‖ ≤ Λ)
    {N : Set M} (hN : N ∈ 𝓝 x) : ∃ (u : κ → M → ℍ[ℝ]) (U : Set M), x ∈ U ∧ U ⊆ N ∧
      ∀ ε : ℝ≥0∞, 0 < ε → F.IsPatch l A u U ∅ ε := by
  set k := T.index x
  set he := T.isLocalFrameOn_gaugeFrame k
  set z : T.piece k := ⟨x, T.mem_source_index x⟩
  have hsc : SigmaCompactSpace (T.piece k) := T.sigmaCompactSpace_piece k
  obtain ⟨θ₀, ε₀, C, hθ₀, hθ₀', hε₀, hC, hgauge⟩ := exists_chart_gauge (M := T.piece k) he
    one_half_pos
  obtain ⟨V₁, hV₁, hE⟩ := hE ε₀ hε₀
  obtain ⟨Λ, V₂, hV₂, hF⟩ := hF
  obtain ⟨V, hVs, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem hN (inter_mem hV₁ hV₂))
  obtain ⟨p, r, R₀, hp, hpx, hpV⟩ := exists_isFrameChart he z
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (hVo.mem_nhds hxV)) hθ₀
  set R := R₀ / 2 with hR
  have hR0 : 0 < R := half_pos hp.pos
  obtain ⟨K, hK, hK'⟩ := hgauge p r R₀ R (2 * Λ) hp hR0 (half_lt_self hp.pos)
  have hbR : ball (0 : E₄) R ⊆ ball 0 R₀ := ball_subset_ball (half_le_self hp.pos.le)
  have hbV (y : E₄) (hy : y ∈ ball (0 : E₄) R) : (p y : M) ∈ V := hpV (mem_image_of_mem p (hbR hy))
  have hB (n : κ) (i : Fin 4) := isConnection_iff.1 (hA n) k i
  set a : (E₄ → ℍ[ℝ]) → κ → E₄ → FormSpace := fun u n y =>
    Local.components (gaugeForm u (formPullback he p (F.localForm k (A n))) y)
  -- the gauges
  have h1 : ∀ᶠ n in (l : Filter κ), ∃ u : E₄ → ℍ[ℝ], (ContDiff ℝ ∞ u ∧ ∀ x, ‖u x‖ = 1) ∧
      ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖a u n x‖ ^ 2 + gradSq (a u n) x) ≤ C * ε₀ ∧
        ∫⁻ x in ball 0 (R / 4), ‖a u n x‖ₑ ^ 5 ≤ ENNReal.ofReal K := by
    filter_upwards [hE, hF] with n hn hn'
    obtain ⟨u, hu, hu1, h2, h3⟩ := hK' (F.localForm k (A n)) (fun i => (hB n i).1)
      (fun i => (hB n i).2.1) ε₀ ⟨hε₀.le, le_rfl⟩ (by
        refine (lintegral_mono_set (t := Subtype.val ⁻¹' V) ?_).trans ((le_of_eq
          (setLIntegral_energyDensity_localForm (hA n) k hVo.measurableSet)).trans
            ((lintegral_mono_set fun y hy => (hVs hy.1).2.1).trans hn))
        rintro _ ⟨y, hy, rfl⟩
        exact hbV y hy)
    have h4 : 2 * (1 / 2 : ℝ) * R = R := by ring
    rw [h4] at h3
    have h6 := (h3 0 le_rfl fun y hy i => norm_selfDualCurvature_localForm_le (hA n)
      (fun i => hn' _ (hVs (hbV y hy)).2.2 i) i).2
    refine ⟨u, ⟨hu, hu1⟩, h2, ?_⟩
    rwa [one_div_mul_eq_div, div_div, show (2 : ℝ) * 2 = 4 by norm_num] at h6
  obtain ⟨u, hu⟩ := h1.choice
  have hR4 : 0 < R / 4 := by positivity
  have hb4 : ball (0 : E₄) (R / 4) ⊆ ball 0 R := ball_subset_ball (by linarith)
  refine ⟨fun n => F.ofPiece k (u n ∘ r), Subtype.val '' (p '' ball 0 (R / 4)),
    ⟨z, ⟨0, mem_ball_self hR4, hpx⟩, rfl⟩, ?_, fun ε hε => ?_⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact (hVs (hbV y (hb4 hy))).1
  -- the forms are close to each other
  have hbd : ∀ᶠ n in (l : Filter κ), ContDiffOn ℝ 1 (a (u n) n) (ball 0 R) ∧
      IntegrableOn (fun x => ‖a (u n) n x‖ ^ 2) (ball 0 R) ∧
        IntegrableOn (gradSq (a (u n) n)) (ball 0 R) ∧
          ∫ x in ball 0 R, (‖a (u n) n x‖ ^ 2 + gradSq (a (u n) n) x) ≤
            (R ^ 2 + 1) * (C * ε₀) := hu.mono fun n hn => by
    have h2 := hp.contDiffOn_components (half_lt_self hp.pos) (fun i => (hB n i).1) hn.1.1 hn.1.2
    have h3 : IntegrableOn (fun x => ‖a (u n) n x‖ ^ 2) (ball 0 R) :=
      ((h2.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    have h4 : IntegrableOn (gradSq (a (u n) n)) (ball 0 R) :=
      integrableOn_gradSq hR0 (h2.of_le (by simp))
    exact ⟨(h2.mono ball_subset_closedBall).of_le (by simp), h3, h4,
      (integral_sq_add_gradSq_le hR0 h3 h4).trans (by gcongr; exact hn.2.1)⟩
  obtain ⟨s, hs, hsε⟩ := exists_forall_eLpNorm_four_le (l := l) (a := fun n => a (u n) n)
    hR0 hbd ENNReal.ofReal_ne_top (hu.mono fun n hn => hn.2.2)
    (ENNReal.div_pos hε.ne' (by norm_num : (4 : ℝ≥0∞) ≠ ⊤))
  have h2 := isPatch_of_chart (F := F) (l := (l : Filter κ)) (Z := ∅) hp (hθ₀'.trans (by norm_num))
    hA hR4 (by linarith [hp.pos]) (hu.mono fun n hn => hn.1) (fun y hy => ?_)
    ⟨s, hs, fun m hm n hn q hq => ?_⟩ (ε := ε / 4)
  · simpa only [image_empty, ENNReal.mul_div_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)] using h2
  · refine ⟨R / 4 - ‖y‖, by simpa using hy.1, ENNReal.ofReal K, ENNReal.ofReal_ne_top,
      hu.mono fun n hn => (lintegral_mono_set (ball_subset_ball' ?_)).trans hn.2.2⟩
    rw [dist_zero_right, sub_add_cancel]
  · rcases hq with rfl | rfl
    · exact (hsε m hm n hn).1
    · exact (hsε m hm n hn).2

/-- **Patches at isolated points** without concentration, where the self-dual curvature need not be
bounded. -/
theorem exists_isPatch_of_isolated {l : Filter κ} [l.NeBot] (hA : ∀ n, F.IsConnection (A n))
    (hE : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    {N : Set M} (hN : N ∈ 𝓝 x) (hF : ∀ y ∈ N, y ≠ x → ∃ Λ : ℝ, ∃ V ∈ 𝓝 y, ∀ᶠ n in l, ∀ z ∈ V,
      ∀ i, ‖F.selfDualCurvature (A n) i z‖ ≤ Λ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (u : κ → M → ℍ[ℝ]) (U Z : Set M), x ∈ U ∧ U ⊆ N ∧ IsClosed Z ∧ Z ⊆ U ∧
      F.IsPatch l A u U Z ε := by
  set k := T.index x
  set he := T.isLocalFrameOn_gaugeFrame k
  set z : T.piece k := ⟨x, T.mem_source_index x⟩
  have hsc : SigmaCompactSpace (T.piece k) := T.sigmaCompactSpace_piece k
  obtain ⟨θ₀, ε₀, C, hθ₀, hθ₀', hε₀, hC, hgauge⟩ :=
    exists_chart_gauge (M := T.piece k) he (show (0 : ℝ) < 1 / 16 by norm_num)
  obtain ⟨S, hS, hSle⟩ := exists_eLpNorm_half_ball_le FormSpace
  obtain ⟨η, hη0, hη⟩ := ENNReal.exists_nnreal_pos_mul_lt (b := ε)
    (by norm_num : (8 : ℝ≥0∞) ≠ ⊤) hε.ne'
  set δ := min ε₀ ((η : ℝ) ^ 2 / (S * C)) with hδ
  have hδ0 : 0 < δ := lt_min hε₀ (by positivity)
  have hδη : √(S * (C * δ)) ≤ η := by
    refine Real.sqrt_le_iff.2 ⟨η.2, ?_⟩
    have h1 := min_le_right ε₀ ((η : ℝ) ^ 2 / (S * C))
    rw [← hδ, le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨V₁, hV₁, hE⟩ := hE δ hδ0
  obtain ⟨V, hVs, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem hN hV₁)
  obtain ⟨p, r, R₀, hp, hpx, hpV⟩ := exists_isFrameChart he z
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (hVo.mem_nhds hxV)) hθ₀
  set R := min (R₀ / 2) 1 with hR
  have hR0 : 0 < R := lt_min (half_pos hp.pos) one_pos
  have hR1 : R ≤ 1 := min_le_right _ _
  have hRR : R < R₀ := (min_le_left _ _).trans_lt (half_lt_self hp.pos)
  have hbR : closedBall (0 : E₄) R ⊆ ball 0 R₀ := closedBall_subset_ball hRR
  have hbV (y : E₄) (hy : y ∈ closedBall (0 : E₄) R) : (p y : M) ∈ V :=
    hpV (mem_image_of_mem p (hbR hy))
  have hB (n : κ) (i : Fin 4) := isConnection_iff.1 (hA n) k i
  -- the self-dual curvature is bounded on an annulus
  have hK : IsCompact ((fun y => (p y : M)) '' (closedBall (0 : E₄) R \ ball 0 (R / 8))) :=
    ((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
      (continuous_subtype_val.comp_continuousOn
        (hp.contMDiffOn.continuousOn.mono (sdiff_subset.trans hbR)))
  obtain ⟨Λ, hΛ⟩ := exists_forall_norm_le_of_isCompact (l := l)
    (f := fun n => F.selfDualCurvature (A n)) hK (by
      rintro _ ⟨y, hy, rfl⟩
      refine hF _ (hVs (hbV y hy.1)).1 fun hyx => hy.2 ?_
      have h1 := hp.left_inv y (hbR hy.1)
      rw [show p y = z from Subtype.ext hyx, ← hpx, hp.left_inv 0 (mem_ball_self hp.pos)] at h1
      rw [← h1]
      exact mem_ball_self (by positivity))
  obtain ⟨K, hK, hK'⟩ := hgauge p r R₀ R (2 * Λ) hp hR0 hRR
  set a : (E₄ → ℍ[ℝ]) → κ → E₄ → FormSpace := fun u n y =>
    Local.components (gaugeForm u (formPullback he p (F.localForm k (A n))) y)
  -- the gauges
  have h1 : ∀ᶠ n in l, ∃ u : E₄ → ℍ[ℝ], (ContDiff ℝ ∞ u ∧ ∀ x, ‖u x‖ = 1) ∧
      ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖a u n x‖ ^ 2 + gradSq (a u n) x) ≤ C * δ ∧
        ∀ y ∈ ball 0 (R / 2) \ closedBall 0 (R / 4),
          ∫⁻ x in ball y (R / 32), ‖a u n x‖ₑ ^ 5 ≤ ENNReal.ofReal K := by
    filter_upwards [hE, hΛ] with n hn hn'
    obtain ⟨u, hu, hu1, h2, h3⟩ := hK' (F.localForm k (A n)) (fun i => (hB n i).1)
      (fun i => (hB n i).2.1) δ ⟨hδ0.le, min_le_left _ _⟩ (by
        refine (lintegral_mono_set (t := Subtype.val ⁻¹' V) ?_).trans ((le_of_eq
          (setLIntegral_energyDensity_localForm (hA n) k hVo.measurableSet)).trans
            ((lintegral_mono_set fun y hy => (hVs hy.1).2).trans hn))
        rintro _ ⟨y, hy, rfl⟩
        exact hbV y (ball_subset_closedBall hy))
    refine ⟨u, ⟨hu, hu1⟩, h2, fun y hy => ?_⟩
    have h4 := mem_ball_zero_iff.1 hy.1
    have h5 : R / 4 < ‖y‖ := by simpa using hy.2
    have h6 (w : E₄) (hw : w ∈ ball y (2 * (1 / 16) * R)) : ‖w - y‖ < R / 8 := by
      rw [mem_ball_iff_norm] at hw
      linarith
    have h7 : ball y (2 * (1 / 16) * R) ⊆ ball 0 R := fun w hw => by
      rw [mem_ball_zero_iff]
      linarith [h6 w hw, norm_le_norm_add_norm_sub' w y]
    have h8 := (h3 y h7 fun w hw i => norm_selfDualCurvature_localForm_le (hA n)
      (fun i => hn' _ ⟨w, ⟨ball_subset_closedBall (h7 hw), fun hw' => ?_⟩, rfl⟩ i) i).2
    · rwa [one_div_mul_eq_div, div_div, show (16 : ℝ) * 2 = 32 by norm_num] at h8
    · rw [mem_ball_zero_iff] at hw'
      linarith [h6 w hw, norm_le_norm_add_norm_sub w y]
  obtain ⟨u, hu⟩ := h1.choice
  have hb2 : ball (0 : E₄) (R / 2) ⊆ closedBall 0 R :=
    (ball_subset_ball (half_le_self hR0.le)).trans ball_subset_closedBall
  have hcl : closedBall (0 : E₄) (R / 4) ⊆ ball 0 (R / 2) := closedBall_subset_ball (by linarith)
  have hmain := isPatch_of_chart (F := F) (l := l) (Z := closedBall 0 (R / 4)) (ε := 2 * η) hp
    (hθ₀'.trans (by norm_num)) hA (half_pos hR0) ((half_lt_self hR0).trans hRR)
    (hu.mono fun n hn => hn.1) (fun y hy => ⟨R / 32, by positivity, ENNReal.ofReal K,
      ENNReal.ofReal_ne_top, hu.mono fun n hn => hn.2.2 y hy⟩) ⟨_, hu, fun m hm n hn q hq => ?_⟩
  · refine ⟨fun n => F.ofPiece k (u n ∘ r), Subtype.val '' (p '' ball 0 (R / 2)),
      Subtype.val '' (p '' closedBall 0 (R / 4)), ⟨z, ⟨0, mem_ball_self (half_pos hR0), hpx⟩, rfl⟩,
      ?_, ?_, image_mono (image_mono hcl), hmain.mono (le_trans (le_of_eq ?_) hη.le)⟩
    · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact (hVs (hbV y (hb2 hy))).1
    · exact (((isCompact_closedBall _ _).image_of_continuousOn (hp.contMDiffOn.continuousOn.mono
        (hcl.trans (hb2.trans hbR)))).image continuous_subtype_val).isClosed
    · ring
  · have h2 (j : κ) (hj : j ∈ {n | (ContDiff ℝ ∞ (u n) ∧ ∀ x, ‖u n x‖ = 1) ∧
        ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖a (u n) n x‖ ^ 2 + gradSq (a (u n) n) x) ≤ C * δ ∧
          ∀ y ∈ ball 0 (R / 2) \ closedBall 0 (R / 4),
            ∫⁻ x in ball y (R / 32), ‖a (u n) n x‖ₑ ^ 5 ≤ ENNReal.ofReal K}) :
        AEStronglyMeasurable (a (u j) j) (volume.restrict (ball 0 (R / 2))) ∧
          eLpNorm (a (u j) j) q (volume.restrict (ball 0 (R / 2))) ≤ η := by
      have h3 := hp.contDiffOn_components hRR (fun i => (hB j i).1) hj.1.1 hj.1.2
      refine ⟨(h3.continuousOn.mono hb2).aestronglyMeasurable measurableSet_ball, ?_⟩
      refine (hSle (a (u j) j) R (C * δ) hR0 hR1 (h3.mono ball_subset_closedBall)
        (((h3.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
          ball_subset_closedBall) (integrableOn_gradSq hR0 (h3.of_le (by simp))) hj.2.1 q
            hq).trans ?_
      exact (ENNReal.ofReal_le_ofReal hδη).trans_eq ENNReal.ofReal_coe_nnreal
    have hq1 : 1 ≤ q := by
      rcases hq with rfl | rfl <;> norm_num
    exact (eLpNorm_sub_le (h2 m hm).1 (h2 n hn).1 hq1).trans
      ((add_le_add (h2 m hm).2 (h2 n hn).2).trans_eq (two_mul _).symm)

end FurtherProofs.InstantonKnot.QuaternionBundle
