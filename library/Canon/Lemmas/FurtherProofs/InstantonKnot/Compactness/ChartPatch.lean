/-
Patches of families of connections from gauges on balls in adapted charts.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Patches
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Piece
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChartPatch

/-!
# Patches in adapted charts

The domain of a gauge of a bundle is a framed manifold, so it has charts adapted to its frame.
Gauges of a family of connections on a ball in such a chart give a patch of the family.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.norm_toForm_localForm_sub`: distances in a gauge.
* `FurtherProofs.InstantonKnot.QuaternionBundle.isPatch_of_chart`: patches.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

open PropertyP PropertyP.Local

/-- The model space. -/
private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {k : T.Index}

/-- **The distance of two connections in a gauge.** -/
theorem norm_toForm_localForm_sub (A B : M → FormSpace) (x : T.piece k) :
    ‖toForm (F.localForm k A - F.localForm k B) x‖ = ‖A x - B x‖ := by
  have h : toForm (F.localForm k A - F.localForm k B) x = F.forms.turn k x (A x - B x) := by
    ext i : 1
    rw [toForm_apply, Pi.sub_apply, Pi.sub_apply, localForm_eq, localForm_eq,
      add_sub_add_right_eq_sub, map_sub]
    rfl
  rw [h, LinearIsometryEquiv.norm_map]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] {κ : Type*} {l : Filter κ}
  {A : κ → M → FormSpace} {p : E₄ → T.piece k} {r : T.piece k → E₄} {R θ ρ : ℝ}

/-- **Patches in adapted charts.** -/
theorem isPatch_of_chart (h : IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R θ)
    (hθ : θ ≤ 1 / 8) (hA : ∀ n, F.IsConnection (A n)) (hρ : 0 < ρ) (hρR : ρ < R)
    {u : κ → E₄ → ℍ[ℝ]} (hu : ∀ᶠ n in l, ContDiff ℝ ∞ (u n) ∧ ∀ x, ‖u n x‖ = 1) {Z : Set E₄}
    (hZ : ∀ y ∈ ball 0 ρ \ Z, ∃ s, 0 < s ∧ ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ᶠ n in l,
      ∫⁻ x in ball y s, ‖components (gaugeForm (u n) (formPullback (T.isLocalFrameOn_gaugeFrame k) p
        (F.localForm k (A n))) x)‖ₑ ^ 5 ≤ K) {ε : ℝ≥0∞}
    (hε : ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∀ q ∈ ({2, 4} : Set ℝ≥0∞),
      eLpNorm (fun y => components (gaugeForm (u m) (formPullback (T.isLocalFrameOn_gaugeFrame k) p
        (F.localForm k (A m))) y) - components (gaugeForm (u n) (formPullback
          (T.isLocalFrameOn_gaugeFrame k) p (F.localForm k (A n))) y)) q
            (volume.restrict (ball 0 ρ)) ≤ ε) :
    F.IsPatch l A (fun n => F.ofPiece k (u n ∘ r)) (Subtype.val '' (p '' ball 0 ρ))
      (Subtype.val '' (p '' Z)) (4 * ε) := by
  set he := T.isLocalFrameOn_gaugeFrame k
  have hsc : SigmaCompactSpace (T.piece k) := T.sigmaCompactSpace_piece k
  have hb := ball_subset_ball (x := (0 : E₄)) hρR.le
  set V := p '' ball 0 ρ with hVdef
  have hVo : IsOpen V := (h.mono hρ hρR.le).isOpen_image
  set w : κ → M → ℍ[ℝ] := fun n => F.ofPiece k (u n ∘ r)
  have hwr (n : κ) : (fun z : T.piece k => F.read k (w n) z) = u n ∘ r :=
    funext fun z => F.read_ofPiece _ z
  have hrd (y : E₄) (hy : y ∈ ball (0 : E₄) ρ) : ContMDiffAt I 𝓘(ℝ, E₄) ∞ r (p y) :=
    h.contMDiffOn_inv.contMDiffAt (h.isOpen_image.mem_nhds (mem_image_of_mem p (hb hy)))
  have hpd (y : E₄) (hy : y ∈ ball (0 : E₄) ρ) : ContMDiffAt 𝓘(ℝ, E₄) I ∞ p y :=
    h.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds (hb hy))
  -- the sections are smooth
  have hur (n : κ) (hn : ContDiff ℝ ∞ (u n) ∧ ∀ x, ‖u n x‖ = 1) (z : T.piece k) (hz : z ∈ V) :
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (u n ∘ r) z ∧ ‖(u n ∘ r) z‖ = 1 := by
    obtain ⟨y, hy, rfl⟩ := hz
    exact ⟨hn.1.contMDiff.contMDiffAt.comp (p y) (hrd y hy), hn.2 _⟩
  have hw (n : κ) (hn : ContDiff ℝ ∞ (u n) ∧ ∀ x, ‖u n x‖ = 1) (x : M)
      (hx : x ∈ Subtype.val '' V) : F.IsSmoothAt (w n) x ∧ ‖w n x‖ = 1 := by
    obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨(MetricBundle.isSmoothAt_iff z.2).2 (contMDiffAt_subtype_iff.1 ?_),
      (F.norm_ofPiece _ z).trans (hur n hn z hz).2⟩
    rw [hwr]
    exact (hur n hn z hz).1
  -- the connections in the chart
  have hlocal (n : κ) (hn : ContDiff ℝ ∞ (u n) ∧ ∀ x, ‖u n x‖ = 1) (z : T.piece k) (hz : z ∈ V)
      (i : Fin 4) : F.localForm k (F.gaugeTransform (w n) (A n)) i z =
        PropertyP.gaugeTransform (T.gaugeFrame k) (u n ∘ r) (F.localForm k (A n)) i z := by
    obtain ⟨h1, h2⟩ := hw n hn z (mem_image_of_mem _ hz)
    rw [localForm_gaugeTransform h1.isDiffAt (norm_ne_zero_iff.1 (by simp [h2])), hwr]
  have hpull (n : κ) (hn : ContDiff ℝ ∞ (u n) ∧ ∀ x, ‖u n x‖ = 1) (y : E₄) (hy : y ∈ ball 0 ρ) :
      formPullback he p (PropertyP.gaugeTransform (T.gaugeFrame k) (u n ∘ r) (F.localForm k (A n)))
        y = gaugeForm (u n) (formPullback he p (F.localForm k (A n))) y := by
    have h1 : (u n ∘ r) ∘ p =ᶠ[𝓝 y] u n := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      simp only [Function.comp_apply, h.left_inv z (hb hz)]
    rw [formPullback_gaugeTransform ((hpd y hy).mdifferentiableAt (by simp))
      ((hur n hn _ (mem_image_of_mem p hy)).1.mdifferentiableAt (by simp)), gaugeForm, gaugeForm,
      h1.fderiv_eq, h1.eq_of_nhds]
  have hvo (N : Set (T.piece k)) (hN : IsOpen N) : IsOpen ((Subtype.val : T.piece k → M) '' N) :=
    (T.isOpen_source k).isOpenMap_subtype_val _ hN
  have hUo : IsOpen (Subtype.val '' V) := hvo V hVo
  have hC' : IsCompact (p '' closedBall 0 ρ) := (isCompact_closedBall _ _).image_of_continuousOn
    (h.contMDiffOn.continuousOn.mono (closedBall_subset_ball hρR))
  have hC : IsCompact (Subtype.val '' (p '' closedBall 0 ρ)) := hC'.image continuous_subtype_val
  have hUC : Subtype.val '' V ⊆ Subtype.val '' (p '' closedBall 0 ρ) :=
    image_mono (image_mono ball_subset_closedBall)
  have hcont (m n : κ) (hm : ContDiff ℝ ∞ (u m) ∧ ∀ x, ‖u m x‖ = 1)
      (hn : ContDiff ℝ ∞ (u n) ∧ ∀ x, ‖u n x‖ = 1) : ContinuousOn (fun x =>
        ‖F.gaugeTransform (w m) (A m) x - F.gaugeTransform (w n) (A n) x‖) (Subtype.val '' V) :=
    fun x hx => (MetricBundle.continuousAt_norm_sub
      ((hA m).isSmoothAt_gaugeTransform (eventually_of_mem (hUo.mem_nhds hx) (hw m hm))).1
      ((hA n).isSmoothAt_gaugeTransform (eventually_of_mem (hUo.mem_nhds hx)
        (hw n hn))).1).continuousWithinAt
  -- norms on the manifold and on the domain of the gauge
  have hvol (N : Set (T.piece k)) (hN : IsOpen N) (f : M → FormSpace) (q : ℝ≥0∞) :
      eLpNorm f q (T.volume.restrict (Subtype.val '' N)) =
        eLpNorm (fun z : T.piece k => f z) q ((frameVolume (T.gaugeFrame k)).restrict N) := by
    have h1 := eLpNorm_comp_val_piece T k f q (hvo N hN).measurableSet
    rw [preimage_image_eq _ Subtype.val_injective, inter_eq_left.2] at h1
    · exact h1.symm
    · rintro _ ⟨z, -, rfl⟩
      exact z.2
  have hmeas (n : κ) (hn : ContDiff ℝ ∞ (u n) ∧ ∀ x, ‖u n x‖ = 1) : ContinuousOn
      (toForm (PropertyP.gaugeTransform (T.gaugeFrame k) (u n ∘ r) (F.localForm k (A n)))) V :=
    continuousOn_toForm_gaugeTransform he hVo (hur n hn) (isConnection_iff.1 (hA n) k)
  refine ⟨hUo, hu.mono hw, ?_, ?_, ⟨_, hu, fun m hm n hn D hD hDU => ?_⟩, _, hC, _, hu,
    fun m _ n _ x hx => absurd (hUC hx.1) hx.2⟩
  · rintro _ ⟨⟨_, ⟨y, hy, rfl⟩, rfl⟩, hyZ⟩
    obtain ⟨s, hs, K, hK, hKn⟩ := hZ y ⟨hy, fun h =>
      hyZ (mem_image_of_mem _ (mem_image_of_mem p h))⟩
    set s' := min s (ρ - ‖y‖)
    have hs' : 0 < s' := lt_min hs (by simpa using hy)
    have hsub : ball y s' ⊆ ball 0 ρ := ball_subset_ball' (by
      rw [dist_zero_right]
      linarith [min_le_right s (ρ - ‖y‖)])
    set N := p '' ball y s'
    have hN : IsOpen N := by
      have h1 : N = p '' ball 0 R ∩ r ⁻¹' ball y s' := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨mem_image_of_mem p (hb (hsub hx)), by
            rwa [mem_preimage, h.left_inv x (hb (hsub hx))]⟩
        · rintro ⟨⟨x, hx, rfl⟩, hxr⟩
          rw [mem_preimage, h.left_inv x hx] at hxr
          exact mem_image_of_mem p hxr
      rw [h1]
      exact h.contMDiffOn_inv.continuousOn.isOpen_inter_preimage h.isOpen_image isOpen_ball
    have hNV : N ⊆ V := image_mono hsub
    -- the reference connection is bounded
    have h0 : F.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, by simp⟩
    have h0c : Continuous (toForm (F.localForm k 0)) := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (isConnection_iff.1 h0 k i).1.continuous)
    obtain ⟨C, hC⟩ := hC'.exists_bound_of_continuousOn h0c.continuousOn
    have := isLocallyFiniteMeasure_frameVolume he
    have hfin : IsFiniteMeasure ((frameVolume (T.gaugeFrame k)).restrict N) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono (hNV.trans (image_mono ball_subset_closedBall))).trans_lt
        hC'.measure_lt_top⟩
    refine ⟨Subtype.val '' N, (hvo N hN).mem_nhds (mem_image_of_mem _ (mem_image_of_mem p
      (mem_ball_self hs'))), 4 * K ^ (1 / 5 : ℝ) +
        eLpNorm (fun _ : T.piece k => C) 5 ((frameVolume (T.gaugeFrame k)).restrict N), ?_, ?_⟩
    · exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK), (memLp_const C).2.ne⟩
    filter_upwards [hu, hKn] with n hn hn'
    refine ⟨fun x hx => hw n hn x (image_mono hNV hx), ?_⟩
    set D := PropertyP.gaugeTransform (T.gaugeFrame k) (u n ∘ r) (F.localForm k (A n)) with hD
    have hDm : AEStronglyMeasurable (toForm D) ((frameVolume (T.gaugeFrame k)).restrict N) :=
      ((hmeas n hn).mono hNV).aestronglyMeasurable hN.measurableSet
    rw [hvol N hN]
    calc _ ≤ eLpNorm (fun z => ‖toForm D z‖ + C) 5 ((frameVolume (T.gaugeFrame k)).restrict N) := by
          refine eLpNorm_mono_ae ?_
          filter_upwards [ae_restrict_mem hN.measurableSet] with z hz
          have h1 := norm_toForm_localForm_sub (F := F) (F.gaugeTransform (w n) (A n)) 0 z
          rw [Pi.zero_apply, sub_zero] at h1
          have h2 : toForm (F.localForm k (F.gaugeTransform (w n) (A n)) - F.localForm k 0) z =
              toForm D z - toForm (F.localForm k 0) z := by
            ext i : 1
            simp only [toForm_apply, Pi.sub_apply, PiLp.sub_apply, hlocal n hn z (hNV hz), hD]
          rw [← h1, h2]
          exact ((norm_sub_le _ _).trans (add_le_add le_rfl (hC z
            (hNV.trans (image_mono ball_subset_closedBall) hz)))).trans (le_abs_self _)
      _ ≤ _ := by
          refine (eLpNorm_add_le hDm.norm aestronglyMeasurable_const (by norm_num)).trans
            (add_le_add ?_ le_rfl)
          rw [eLpNorm_norm]
          refine (h.eLpNorm_toForm_le hθ measurableSet_ball (hsub.trans hb) (by norm_num)
            hDm).trans ?_
          gcongr
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
            ENNReal.toReal_ofNat]
          refine ENNReal.rpow_le_rpow (le_trans ?_ hn') (by norm_num)
          refine (le_of_eq (setLIntegral_congr_fun measurableSet_ball fun z hz => ?_)).trans
            (lintegral_mono_set (ball_subset_ball (min_le_left _ _)))
          rw [ENNReal.rpow_ofNat, hD, hpull n hn z (hsub hz)]
  · obtain ⟨s, hs, hsε⟩ := hε
    refine ⟨_, inter_mem hs hu, fun m hm n hn q hq => ?_⟩
    have hq1 : 1 ≤ q := by
      rcases hq with rfl | rfl <;> norm_num
    set D := PropertyP.gaugeTransform (T.gaugeFrame k) (u m ∘ r) (F.localForm k (A m)) -
      PropertyP.gaugeTransform (T.gaugeFrame k) (u n ∘ r) (F.localForm k (A n)) with hD
    rw [hvol V hVo]
    calc _ = eLpNorm (toForm D) q ((frameVolume (T.gaugeFrame k)).restrict V) := by
          refine eLpNorm_congr_norm_ae ?_
          filter_upwards [ae_restrict_mem hVo.measurableSet] with z hz
          rw [Pi.sub_apply, ← norm_toForm_localForm_sub (F := F)]
          congr 1
          ext i : 1
          simp only [toForm_apply, Pi.sub_apply, hlocal m hm.2 z hz, hlocal n hn.2 z hz, hD]
      _ ≤ 4 * eLpNorm (fun y => Local.components (formPullback he p D y)) q
            (volume.restrict (ball 0 ρ)) :=
          h.eLpNorm_toForm_le hθ measurableSet_ball hb hq1
            (((hmeas m hm.2).sub (hmeas n hn.2)).aestronglyMeasurable hVo.measurableSet)
      _ ≤ 4 * ε := by
          gcongr
          refine (le_of_eq (eLpNorm_congr_ae ?_)).trans (hsε m hm.1 n hn.1 q hq)
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          rw [hD, formPullback_sub, map_sub, hpull m hm.2 y hy, hpull n hn.2 y hy]
  · obtain ⟨C, hC⟩ := (hC.of_isClosed_subset hD (hDU.trans hUC)).exists_bound_of_continuousOn
      ((hcont m n hm hn).mono hDU)
    exact ⟨C, fun x hx => (le_abs_self _).trans (hC x hx)⟩

end FurtherProofs.InstantonKnot.QuaternionBundle
