/-
Patches of families of connections whose self-dual curvature is bounded in a Lebesgue space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.PointPatch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.SlowGrowthGauge

/-!
# Patches and Lebesgue spaces

A family of connections whose energy does not concentrate at a point has gauges near this point in
which the connections are as close to each other as one likes, if the self-dual curvature is bounded
in `L^(5/2)` near the point.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.isPatch_of_gauges`: a patch from gauges on a ball.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isPatch_of_eLpNorm`: patches at points.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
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
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {κ : Type*} {A : κ → M → FormSpace} {x : M}

omit [T2Space M] in
/-- The norms of the self-dual curvature in a gauge. -/
theorem eLpNorm_selfDualForm_localForm {A : M → FormSpace} (hA : F.IsConnection A) (k : T.Index)
    (q : ℝ≥0∞) {s : Set M} (hs : MeasurableSet s) :
    eLpNorm (selfDualForm (PropertyP.selfDualCurvature (T.isLocalFrameOn_gaugeFrame k)
      (F.localForm k A))) q ((frameVolume (T.gaugeFrame k)).restrict (Subtype.val ⁻¹' s)) =
        eLpNorm (selfDualForm (F.selfDualCurvature A)) q (T.volume.restrict (s ∩ T.source k)) := by
  rw [← eLpNorm_comp_val_piece T k _ q hs]
  refine eLpNorm_congr_norm_ae (ae_of_all _ fun z => ?_)
  refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_selfDualForm_sq, norm_selfDualForm_sq, sum_norm_selfDualCurvature_localForm_sq hA]

omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [SigmaCompactSpace M] in
/-- The norms of the self-dual curvature are bounded by those of its components. -/
theorem eLpNorm_selfDualForm_le {A : M → FormSpace} (hA : F.IsConnection A) {q : ℝ≥0∞} (hq : 1 ≤ q)
    {μ : Measure M} : eLpNorm (selfDualForm (F.selfDualCurvature A)) q μ ≤
      ∑ i, eLpNorm (F.selfDualCurvature A i) q μ := by
  have hm (i) : AEStronglyMeasurable (fun x => ‖F.selfDualCurvature A i x‖) μ :=
    ((PiLp.continuous_apply 2 _ i.succ).comp_aestronglyMeasurable
      (F.isSmooth_selfDualCurvature hA.1).stronglyMeasurable.aestronglyMeasurable).norm
  refine (eLpNorm_mono_real fun x => ?_).trans ((eLpNorm_sum_le (fun i _ => hm i) hq).trans_eq
    (Finset.sum_congr rfl fun i _ => eLpNorm_norm _))
  rw [Finset.sum_apply]
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun i _ => norm_nonneg _)
  rw [norm_selfDualForm_sq]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _

/-- **Patches from gauges on a ball** in which the forms are bounded in `L⁵` and their derivatives
in `L²`. -/
theorem isPatch_of_gauges {l : Ultrafilter κ} {p : E₄ → T.piece k} {r : T.piece k → E₄}
    {R₀ R θ B K : ℝ} (hp : IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R₀ θ) (hθ : θ ≤ 1 / 8)
    (hA : ∀ n, F.IsConnection (A n)) (hR : 0 < R) (hRR : R < R₀) {u : κ → E₄ → ℍ[ℝ]}
    (hu : ∀ᶠ n in (l : Filter κ), (ContDiff ℝ ∞ (u n) ∧ ∀ x, ‖u n x‖ = 1) ∧
      ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖Local.components (gaugeForm (u n)
        (formPullback (T.isLocalFrameOn_gaugeFrame k) p (F.localForm k (A n))) x)‖ ^ 2 +
          gradSq (fun y => Local.components (gaugeForm (u n)
            (formPullback (T.isLocalFrameOn_gaugeFrame k) p (F.localForm k (A n))) y)) x) ≤ B ∧
      ∫⁻ x in ball 0 (R / 4), ‖Local.components (gaugeForm (u n)
        (formPullback (T.isLocalFrameOn_gaugeFrame k) p (F.localForm k (A n))) x)‖ₑ ^ 5 ≤
          ENNReal.ofReal K) {ε : ℝ≥0∞} (hε : 0 < ε) :
    F.IsPatch l A (fun n => F.ofPiece k (u n ∘ r)) (Subtype.val '' (p '' ball 0 (R / 4))) ∅ ε := by
  set a : κ → E₄ → FormSpace := fun n y => Local.components (gaugeForm (u n)
    (formPullback (T.isLocalFrameOn_gaugeFrame k) p (F.localForm k (A n))) y)
  have hR4 : 0 < R / 4 := by positivity
  have hbd : ∀ᶠ n in (l : Filter κ), ContDiffOn ℝ 1 (a n) (ball 0 R) ∧
      IntegrableOn (fun x => ‖a n x‖ ^ 2) (ball 0 R) ∧ IntegrableOn (gradSq (a n)) (ball 0 R) ∧
        ∫ x in ball 0 R, (‖a n x‖ ^ 2 + gradSq (a n) x) ≤ (R ^ 2 + 1) * B := hu.mono fun n hn => by
    have h2 := hp.contDiffOn_components hRR (fun i => (isConnection_iff.1 (hA n) k i).1) hn.1.1
      hn.1.2
    have h3 : IntegrableOn (fun x => ‖a n x‖ ^ 2) (ball 0 R) :=
      ((h2.continuousOn.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set
        ball_subset_closedBall
    have h4 : IntegrableOn (gradSq (a n)) (ball 0 R) := integrableOn_gradSq hR (h2.of_le (by simp))
    exact ⟨(h2.mono ball_subset_closedBall).of_le (by simp), h3, h4,
      (integral_sq_add_gradSq_le hR h3 h4).trans (by gcongr; exact hn.2.1)⟩
  obtain ⟨s, hs, hsε⟩ := exists_forall_eLpNorm_four_le (l := l) (a := a) hR hbd
    ENNReal.ofReal_ne_top (hu.mono fun n hn => hn.2.2)
    (ENNReal.div_pos hε.ne' (by norm_num : (4 : ℝ≥0∞) ≠ ⊤))
  have h2 := isPatch_of_chart (F := F) (l := (l : Filter κ)) (Z := ∅) hp hθ hA hR4 (by linarith)
    (hu.mono fun n hn => hn.1) (fun y hy => ?_) ⟨s, hs, fun m hm n hn q hq => ?_⟩ (ε := ε / 4)
  · simpa only [image_empty, ENNReal.mul_div_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)] using h2
  · refine ⟨R / 4 - ‖y‖, by simpa using hy.1, ENNReal.ofReal K, ENNReal.ofReal_ne_top,
      hu.mono fun n hn => (lintegral_mono_set (ball_subset_ball' ?_)).trans hn.2.2⟩
    rw [dist_zero_right, sub_add_cancel]
  · rcases hq with rfl | rfl
    · exact (hsε m hm n hn).1
    · exact (hsε m hm n hn).2

/-- **Patches at points without concentration**, near which the self-dual curvature is bounded in a
Lebesgue space. -/
theorem exists_isPatch_of_eLpNorm {l : Ultrafilter κ} (hA : ∀ n, F.IsConnection (A n))
    (hE : ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hF : ∃ Λ : ℝ≥0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ i,
      eLpNorm (F.selfDualCurvature (A n) i) (5 / 2) (T.volume.restrict V) ≤ Λ)
    {N : Set M} (hN : N ∈ 𝓝 x) : ∃ (u : κ → M → ℍ[ℝ]) (U : Set M), x ∈ U ∧ U ⊆ N ∧
      ∀ ε : ℝ≥0∞, 0 < ε → F.IsPatch l A u U ∅ ε := by
  set k := T.index x
  set he := T.isLocalFrameOn_gaugeFrame k
  set z : T.piece k := ⟨x, T.mem_source_index x⟩
  have hsc : SigmaCompactSpace (T.piece k) := T.sigmaCompactSpace_piece k
  obtain ⟨θ₀, ε₀, C, hθ₀, hθ₀', hε₀, hC, hgauge⟩ :=
    exists_chart_gauge_of_eLpNorm (M := T.piece k) he
  obtain ⟨V₁, hV₁, hE⟩ := hE ε₀ hε₀
  obtain ⟨Λ, V₂, hV₂, hF⟩ := hF
  obtain ⟨V, hVs, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem hN (inter_mem hV₁ hV₂))
  obtain ⟨p, r, R₀, hp, hpx, hpV⟩ := exists_isFrameChart he z
    (continuous_subtype_val.continuousAt.preimage_mem_nhds (hVo.mem_nhds hxV)) hθ₀
  set R := R₀ / 2 with hR
  have hR0 : 0 < R := half_pos hp.pos
  have hRR : R < R₀ := half_lt_self hp.pos
  obtain ⟨K, hK⟩ := hgauge p r R₀ R (3 * Λ) hp hR0 hRR
  have hbV (y : E₄) (hy : y ∈ ball (0 : E₄) R) : (p y : M) ∈ V :=
    hpV (mem_image_of_mem p (ball_subset_ball hRR.le hy))
  have hpb : p '' ball 0 R ⊆ Subtype.val ⁻¹' V := image_subset_iff.2 hbV
  have hB (n : κ) (i : Fin 4) := isConnection_iff.1 (hA n) k i
  have hV₂' : V ∩ T.source k ⊆ V₂ := fun y hy => (hVs hy.1).2.2
  have hq : (1 : ℝ≥0∞) ≤ 5 / 2 :=
    (ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)).2 (by norm_num)
  -- the gauges
  have h1 : ∀ᶠ n in (l : Filter κ), ∃ u : E₄ → ℍ[ℝ], (ContDiff ℝ ∞ u ∧ ∀ x, ‖u x‖ = 1) ∧
      ∫ x in ball 0 R, ((R ^ 2)⁻¹ * ‖Local.components (gaugeForm u
        (formPullback he p (F.localForm k (A n))) x)‖ ^ 2 + gradSq (fun y =>
          Local.components (gaugeForm u (formPullback he p (F.localForm k (A n))) y)) x) ≤
            C * ε₀ ∧
        ∫⁻ x in ball 0 (R / 4), ‖Local.components (gaugeForm u
          (formPullback he p (F.localForm k (A n))) x)‖ₑ ^ 5 ≤ ENNReal.ofReal K := by
    filter_upwards [hE, hF] with n hn hn'
    obtain ⟨u, hu, hu1, h2, h3⟩ := hK (F.localForm k (A n)) (fun i => (hB n i).1)
      (fun i => (hB n i).2.1) ε₀ ⟨hε₀.le, le_rfl⟩
      ((lintegral_mono_set hpb).trans ((le_of_eq
        (setLIntegral_energyDensity_localForm (hA n) k hVo.measurableSet)).trans
          ((lintegral_mono_set fun y hy => (hVs hy.1).2.1).trans hn)))
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hpb le_rfl)).trans
        ((eLpNorm_selfDualForm_localForm (hA n) k _ hVo.measurableSet).trans_le
          ((eLpNorm_mono_measure _ (Measure.restrict_mono hV₂' le_rfl)).trans
            ((eLpNorm_selfDualForm_le (hA n) hq).trans
              ((Finset.sum_le_sum fun i _ => hn' i).trans_eq (by simp))))))
    exact ⟨u, ⟨hu, hu1⟩, h2, h3⟩
  obtain ⟨u, hu⟩ := h1.choice
  have hb4 : ball (0 : E₄) (R / 4) ⊆ ball 0 R := ball_subset_ball (by linarith)
  refine ⟨fun n => F.ofPiece k (u n ∘ r), Subtype.val '' (p '' ball 0 (R / 4)),
    ⟨z, ⟨0, mem_ball_self (by positivity), hpx⟩, rfl⟩, ?_, fun ε hε =>
      isPatch_of_gauges hp (hθ₀'.trans (by norm_num)) hA hR0 hRR hu hε⟩
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact (hVs (hbV y (hb4 hy))).1

end FurtherProofs.InstantonKnot.QuaternionBundle
