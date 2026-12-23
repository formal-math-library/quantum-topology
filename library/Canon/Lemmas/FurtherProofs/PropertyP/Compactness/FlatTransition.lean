/-
Transition functions between gauges in which connection forms tend to zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartPatch
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ConstantLimit

/-!
# Transition functions of nearly flat connections

If the forms of a family of connections tend to zero in mean square in the gauges of two patches,
then the transition functions have a locally constant limit.

## Main results

* `FurtherProofs.PropertyP.IsFrameChart.eLpNorm_formPullback_le`: norms of forms in coordinates.
* `FurtherProofs.PropertyP.exists_transition_limit`: the limit of the transition functions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.PropertyP

open Local

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The norms of a form in the coordinates of an adapted chart. -/
theorem IsFrameChart.eLpNorm_formPullback_le {p : E₄ → M} {r : M → E₄} {R θ : ℝ}
    (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1) {s : Set E₄} (hs : MeasurableSet s)
    (hsR : s ⊆ ball 0 R) {B : Fin 4 → M → ℍ[ℝ]}
    (hB : AEStronglyMeasurable (toForm B) ((frameVolume e).restrict (p '' s))) :
    eLpNorm (formPullback he p B) 2 (volume.restrict s) ≤
      20 * eLpNorm (toForm B) 2 ((frameVolume e).restrict (p '' s)) := by
  obtain ⟨-, h2⟩ := h.restrict_image_le hs hsR
  have hm : AEMeasurable p (volume.restrict s) :=
    (h.contMDiffOn.continuousOn.mono hsR).aemeasurable hs
  have h3 : AEStronglyMeasurable (toForm B) ((volume.restrict s).map p) :=
    (hB.smul_measure 2).mono_measure h2
  have h4 : (2 : ℝ≥0∞) ^ (1 / 2 : ℝ≥0∞).toReal ≤ 2 := by
    refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two ?_).trans_eq (ENNReal.rpow_one 2)
    norm_num
  calc eLpNorm (formPullback he p B) 2 (volume.restrict s)
      ≤ 10 * eLpNorm (toForm B ∘ p) 2 (volume.restrict s) := by
        have h5 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 10) (p := 2) (μ := volume.restrict s)
          (f := formPullback he p B) (g := toForm B ∘ p) (by
            filter_upwards [ae_restrict_mem hs] with y hy
            refine (h.norm_formPullback_le (hsR hy) fun i =>
              PiLp.norm_apply_le (toForm B (p y)) i).trans ?_
            exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        simpa using h5
    _ ≤ 10 * (2 * eLpNorm (toForm B) 2 ((frameVolume e).restrict (p '' s))) := by
        gcongr
        rw [← eLpNorm_map_measure h3 hm]
        refine (eLpNorm_mono_measure _ h2).trans ((eLpNorm_smul_measure_le _ _ _ _).trans ?_)
        rw [smul_eq_mul]
        gcongr
    _ = _ := by
        rw [← mul_assoc]
        norm_num

variable [T2Space M] [SigmaCompactSpace M]

/-- The covariant derivative of a gauge in the coordinates of an adapted chart is bounded by the
form in this gauge. -/
theorem IsFrameChart.eLpNorm_leftCovDeriv_le {p : E₄ → M} {r : M → E₄} {R θ : ℝ}
    (h : IsFrameChart he p r R θ) (hθ : θ ≤ 1) {G : Type*} [Group G] [MulAction G M]
    {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) {w : M → ℍ[ℝ]} {W : Set M}
    (hW : IsOpen W) (hpW : p '' ball 0 R ⊆ W)
    (hw : ∀ x ∈ W, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x ∧ ‖w x‖ = 1) :
    ContDiffOn ℝ ∞ (w ∘ p) (ball 0 R) ∧
      eLpNorm (leftCovDeriv (formPullback he p A) (w ∘ p)) 2 (volume.restrict (ball 0 R)) ≤
        20 * eLpNorm (toForm (gaugeTransform e w A)) 2 ((frameVolume e).restrict W) := by
  have hpd : ∀ y ∈ ball (0 : E₄) R, ContMDiffAt 𝓘(ℝ, E₄) I ∞ p y := fun y hy =>
    h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hy)
  have hmem : ∀ y ∈ ball (0 : E₄) R, p y ∈ W := fun y hy => hpW (mem_image_of_mem p hy)
  refine ⟨fun y hy => (((hw _ (hmem y hy)).1.comp y (hpd y hy)).contDiffAt).contDiffWithinAt, ?_⟩
  have h2 := h.eLpNorm_formPullback_le hθ measurableSet_ball Subset.rfl
    (((continuousOn_toForm_gaugeTransform he hW hw hA).mono hpW).aestronglyMeasurable
      h.isOpen_image.measurableSet)
  refine (le_of_eq (eLpNorm_congr_norm_ae ?_)).trans (h2.trans ?_)
  · filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    obtain ⟨h3, h4⟩ := hw _ (hmem y hy)
    rw [← norm_gaugeForm (u := w ∘ p) (x := y) h4, ← formPullback_gaugeTransform
      ((hpd y hy).mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))]
  · gcongr

variable [I.Boundaryless] {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {κ : Type*} {A : κ → Fin 4 → M → ℍ[ℝ]} {u v : κ → M → ℍ[ℝ]} {U V : Set M} {ε : ℝ≥0∞}

/-- Limits of the transition functions of nearly flat connections are locally constant. -/
theorem eventually_eq_of_tendsto_transition {l : Filter κ} [l.NeBot]
    (hA : ∀ n, IsConnection I q (A n)) (hu : IsPatch he q l A u U ∅ ε)
    (hv : IsPatch he q l A v V ∅ ε) (hu0 : Tendsto (fun n =>
      eLpNorm (toForm (gaugeTransform e (u n) (A n))) 2 ((frameVolume e).restrict U)) l (𝓝 0))
    (hv0 : Tendsto (fun n =>
      eLpNorm (toForm (gaugeTransform e (v n) (A n))) 2 ((frameVolume e).restrict V)) l (𝓝 0))
    {g : M → ℍ[ℝ]} (hlim : TendstoLocallyUniformlyOn (fun n x => star (u n x) * v n x) g l (U ∩ V))
    {x : M} (hx : x ∈ U ∩ V) : ∀ᶠ y in 𝓝 x, g y = g x := by
  obtain ⟨p, r, R, hp, rfl, hpO⟩ :=
    exists_isFrameChart he x ((hu.isOpen.inter hv.isOpen).mem_nhds hx) one_pos
  have hR2 : 0 < R / 2 := half_pos hp.pos
  have hcl : closure (ball (0 : E₄) (R / 2)) ⊆ ball 0 R :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (half_lt_self hp.pos))
  have hb : ball (0 : E₄) (R / 2) ⊆ ball 0 R := subset_closure.trans hcl
  have hmem : ∀ y ∈ ball (0 : E₄) R, p y ∈ U ∩ V := fun y hy => hpO (mem_image_of_mem p hy)
  have hstar : StarModule ℝ ℍ[ℝ] :=
    ⟨fun s q => by rw [star_trivial s]; exact Quaternion.star_smul s q⟩
  have key : ∀ᶠ n in l, ContDiffOn ℝ 1 ((fun x => star (u n x) * v n x) ∘ p) (ball 0 R) ∧
      eLpNorm (fderiv ℝ ((fun x => star (u n x) * v n x) ∘ p)) 2
        (volume.restrict (ball 0 (R / 2))) ≤
      20 * eLpNorm (toForm (gaugeTransform e (u n) (A n))) 2 ((frameVolume e).restrict U) +
        20 * eLpNorm (toForm (gaugeTransform e (v n) (A n))) 2 ((frameVolume e).restrict V) := by
    filter_upwards [hu.eventually_contMDiffAt, hv.eventually_contMDiffAt] with n hun hvn
    obtain ⟨h1, h2⟩ := hp.eLpNorm_leftCovDeriv_le le_rfl (hA n) hu.isOpen
      (hpO.trans inter_subset_left) hun
    obtain ⟨h3, h4⟩ := hp.eLpNorm_leftCovDeriv_le le_rfl (hA n) hv.isOpen
      (hpO.trans inter_subset_right) hvn
    have hc : ContinuousOn (formPullback he p (A n)) (ball 0 R) :=
      (contDiffOn_formPullback isOpen_ball hp.contMDiffOn fun i => (hA n i).1).continuousOn
    refine ⟨((starL' ℝ (A := ℍ[ℝ])).contDiff.comp_contDiffOn (h1.of_le (by simp))).mul
      (h3.of_le (by simp)), ?_⟩
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono hb le_rfl)).trans ?_
    refine le_trans (eLpNorm_mono_ae_real ?_) ((eLpNorm_add_le
      ((continuousOn_leftCovDeriv isOpen_ball hc (h1.of_le (by simp))).norm.aestronglyMeasurable
        measurableSet_ball)
      ((continuousOn_leftCovDeriv isOpen_ball hc (h3.of_le (by simp))).norm.aestronglyMeasurable
        measurableSet_ball) one_le_two).trans (add_le_add
        ((eLpNorm_norm _).trans_le h2) ((eLpNorm_norm _).trans_le h4)))
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact norm_fderiv_star_mul_le (re_formPullback fun i x => (hA n i).2.1 x)
      ((h1.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
      ((h3.contDiffAt (isOpen_ball.mem_nhds hy)).differentiableAt (by simp))
      (hun _ (hmem y hy).1).2 (hvn _ (hmem y hy).2).2
  have hgrad : Tendsto (fun n => eLpNorm (fderiv ℝ ((fun x => star (u n x) * v n x) ∘ p)) 2
      (volume.restrict (ball 0 (R / 2)))) l (𝓝 0) := by
    have h1 := (ENNReal.Tendsto.const_mul (a := 20) hu0 (.inr (by simp))).add
      (ENNReal.Tendsto.const_mul (a := 20) hv0 (.inr (by simp)))
    rw [mul_zero, add_zero] at h1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun _ => zero_le) (key.mono fun n hn => hn.2)
  filter_upwards [(hp.mono hR2 (half_le_self hp.pos.le)).isOpen_image.mem_nhds
    (mem_image_of_mem p (mem_ball_self hR2))]
  rintro _ ⟨y, hy, rfl⟩
  exact eq_of_tendsto_eLpNorm_fderiv volume isOpen_ball isOpen_ball isBounded_ball
    (convex_ball 0 _) hcl (key.mono fun n hn => hn.1) hgrad (hlim.comp p (fun y hy =>
      hmem y (hb hy)) (hp.contMDiffOn.continuousOn.mono hb)) hy (mem_ball_self hR2)

/-- **The transition functions of nearly flat connections** have locally constant limits. -/
theorem exists_transition_limit {l : Ultrafilter κ} (ht : IsTwist e q)
    (hA : ∀ n, IsConnection I q (A n)) (hu : IsPatch he q l A u U ∅ ε)
    (hv : IsPatch he q l A v V ∅ ε) (hu0 : Tendsto (fun n =>
      eLpNorm (toForm (gaugeTransform e (u n) (A n))) 2 ((frameVolume e).restrict U)) l (𝓝 0))
    (hv0 : Tendsto (fun n =>
      eLpNorm (toForm (gaugeTransform e (v n) (A n))) 2 ((frameVolume e).restrict V)) l (𝓝 0)) :
    ∃ g : M → ℍ[ℝ], IsTwisted q g ∧
      TendstoLocallyUniformlyOn (fun n x => (u n x)⁻¹ * v n x) g l (U ∩ V) ∧
        ∀ x ∈ U ∩ V, ‖g x‖ = 1 ∧ ∀ᶠ y in 𝓝 x, g y = g x := by
  classical
  have hn1 : ∀ᶠ n in (l : Filter κ), ∀ x ∈ U ∩ V, ‖u n x‖ = 1 ∧ ‖v n x‖ = 1 := by
    filter_upwards [hu.eventually_contMDiffAt, hv.eventually_contMDiffAt] with n h1 h2 x hx
    exact ⟨(h1 x hx.1).2, (h2 x hx.2).2⟩
  obtain ⟨g₀, hg₀⟩ := exists_tendstoLocallyUniformlyOn (l := l) (O := U ∩ V)
    (g := fun n x => star (u n x) * v n x) (0 : ℍ[ℝ]) (C := 1) (fun x hx => by
      filter_upwards [hn1] with n h1
      simp [(h1 x hx).1, (h1 x hx).2]) fun x hx ε hε => by
        obtain ⟨W, hW, h⟩ := (hu.isTame x ⟨hx.1, notMem_empty x⟩).exists_eventually_norm_sub_le
          (hv.isTame x ⟨hx.2, notMem_empty x⟩) (fun n i => (hA n i).1) (fun n i => (hA n i).2.1) hε
        exact ⟨W, mem_nhdsWithin_of_mem_nhds hW, h.mono fun n hn y hy => by
          rw [dist_eq_norm]
          exact hn y hy⟩
  set g : M → ℍ[ℝ] := fun x => if x ∈ U ∩ V then g₀ x else 0 with hg
  have hlim : TendstoLocallyUniformlyOn (fun n x => star (u n x) * v n x) g l (U ∩ V) :=
    hg₀.congr_right fun x hx => (if_pos hx).symm
  have hlim' : TendstoLocallyUniformlyOn (fun n x => (u n x)⁻¹ * v n x) g l (U ∩ V) :=
    hlim.congr_inseparable (hn1.mono fun n hn x hx => .of_eq (by
      rw [star_eq_inv_of_norm (hn x hx).1]))
  refine ⟨g, fun c x => ?_, hlim', fun x hx => ⟨?_,
    eventually_eq_of_tendsto_transition hA hu hv hu0 hv0 hlim hx⟩⟩
  · by_cases hx : x ∈ U ∩ V
    · have hcx : c • x ∈ U ∩ V := ⟨hu.smul_mem c x hx.1, hv.smul_mem c x hx.2⟩
      refine tendsto_nhds_unique (hlim'.tendsto_at hcx) (((hlim'.tendsto_at hx).const_mul
        (q c)).mul_const (q c)⁻¹ |>.congr fun n => ?_)
      exact ((hu.isTwisted n).inv.mul ht.ne_zero (hv.isTwisted n) c x).symm
    · have hcx : c • x ∉ U ∩ V := fun h => hx (by
        rw [← inv_smul_smul c x]
        exact ⟨hu.smul_mem c⁻¹ _ h.1, hv.smul_mem c⁻¹ _ h.2⟩)
      simp only [hg, if_neg hx, if_neg hcx, mul_zero, zero_mul]
  · refine tendsto_nhds_unique (hlim'.tendsto_at hx).norm (tendsto_const_nhds.congr' ?_)
    filter_upwards [hn1] with n h1
    simp [(h1 x hx).1, (h1 x hx).2]

end FurtherProofs.PropertyP
