/-
Gauges on small shells with a given value at a point.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.ShellGauge

/-!
# Gauges on small shells with a given value

A gauge transformation on a small shell about a point can be changed by one which is constant in
some gauge, so that its value at some point is one.  This changes the transform of a connection
little.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_gauge_eq_one`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

open PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The product with another gauge transformation. -/
theorem norm_gaugeTransform_mul_le {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v : M → ℍ[ℝ]} {x : M} (hu : F.IsDiffAt u x)
    (hu1 : ‖u x‖ = 1) (hv : F.IsDiffAt v x) (hv1 : ‖v x‖ = 1) :
    ‖F.gaugeTransform (u * v) A x‖ ≤ ‖F.gaugeTransform u A x‖ + ‖F.gradient v x‖ := by
  have h : F.gaugeTransform (u * v) A x =
      (WithLp.toLp 2 fun i => (v x)⁻¹ * F.gaugeTransform u A x i * v x :
        PiLp 2 fun _ : Fin n => ℍ[ℝ]) + WithLp.toLp 2 fun i => (v x)⁻¹ * F.deriv i v x := by
    rw [gaugeTransform_mul_apply hu hv (norm_ne_zero_iff.1 (by simp [hu1]))]
    rfl
  rw [h]
  refine (norm_add_le _ _).trans_eq ?_
  simp [PiLp.norm_eq_of_L2, hv1, MetricBundle.gradient_apply]

variable [FiniteDimensional ℝ E]

/-- Open sets in an adapted chart of the domain of a gauge. -/
theorem _root_.FurtherProofs.PropertyP.IsFrameChart.isOpen_image_val {n : ℕ}
    {T : MetricFrame I M n} {k : T.Index} {p : EuclideanSpace ℝ (Fin n) → T.piece k}
    {r : T.piece k → EuclideanSpace ℝ (Fin n)} {R θ : ℝ}
    (hp : IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R θ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : IsOpen S) (hSR : S ⊆ ball 0 R) :
    IsOpen ((fun y => (p y : M)) '' S) := by
  have h : p '' S = p '' ball 0 R ∩ r ⁻¹' S := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨mem_image_of_mem p (hSR hy), by rwa [mem_preimage, hp.left_inv y (hSR hy)]⟩
    · rintro _ ⟨⟨y, hy, rfl⟩, hyr⟩
      rw [mem_preimage, hp.left_inv y hy] at hyr
      exact mem_image_of_mem p hyr
  rw [← image_image Subtype.val p, h]
  exact (T.isOpen_source k).isOpenMap_subtype_val _
    (hp.contMDiffOn_inv.continuousOn.isOpen_inter_preimage hp.isOpen_image hS)

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M]

/-- Volumes in an adapted chart of the domain of a gauge. -/
theorem _root_.FurtherProofs.PropertyP.IsFrameChart.volume_image_val_le {n : ℕ}
    {T : MetricFrame I M n} {k : T.Index} {p : EuclideanSpace ℝ (Fin n) → T.piece k}
    {r : T.piece k → EuclideanSpace ℝ (Fin n)} {R θ : ℝ}
    (hp : IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R θ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS : MeasurableSet S) (hSR : S ⊆ ball 0 R) :
    T.volume ((fun y => (p y : M)) '' S) ≤ 2 * volume S := by
  rw [← Measure.restrict_eq_self T.volume (t := T.source k) (image_subset_iff.2 fun y _ => (p y).2),
    ← T.map_frameVolume_gaugeFrame, (T.measurableEmbedding_val k).map_apply, ← image_image
      Subtype.val p, preimage_image_eq _ Subtype.val_injective]
  exact (hp.frameVolume_image_le hS hSR).1

variable [T2Space M] {T : MetricFrame I M 4} {k : T.Index}

/-- **Gauges on small shells whose value at a point is one.** -/
theorem exists_gauge_eq_one (F : QuaternionBundle T) {p : EuclideanSpace ℝ (Fin 4) → T.piece k}
    {r : T.piece k → EuclideanSpace ℝ (Fin 4)} {R θ : ℝ}
    (hp : IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R θ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ ∈ Ioo 0 R, ∀ {A : M → FormSpace} {v : M → ℍ[ℝ]}, F.IsConnection A →
      (∀ x ∈ shell p ρ, F.IsSmoothAt v x ∧ ‖v x‖ = 1) → ∀ x₀ ∈ shell p ρ, ∃ w : M → ℍ[ℝ],
        (∀ x ∈ shell p ρ, F.IsSmoothAt w x ∧ ‖w x‖ = 1) ∧ w x₀ = 1 ∧
          eLpNorm (F.gaugeTransform w A) 5 (T.volume.restrict (shell p ρ)) ≤
            eLpNorm (F.gaugeTransform v A) 5 (T.volume.restrict (shell p ρ)) +
              ENNReal.ofReal (C * ρ ^ (4 / 5 : ℝ)) := by
  have hK : IsCompact ((fun y => (p y : M)) '' closedBall 0 (5 * R / 6)) :=
    (isCompact_closedBall _ _).image_of_continuousOn (continuous_subtype_val.comp_continuousOn
      (hp.contMDiffOn.continuousOn.mono (closedBall_subset_ball (by linarith [hp.pos]))))
  obtain ⟨C, hC0, hC⟩ := F.exists_norm_form_le hK (image_subset_iff.2 fun y _ => (p y).2)
  set c : ℝ := (2 * volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal ^ (1 / 5 : ℝ)
  refine ⟨2 * C * c, by positivity, fun ρ hρ A v hA hv x₀ hx₀ => ?_⟩
  have hsub : {y : EuclideanSpace ℝ (Fin 4) | ρ / 2 < ‖y‖ ∧ ‖y‖ < 5 * ρ / 6} ⊆ ball 0 ρ :=
    fun y hy => mem_ball_zero_iff.2 (by linarith [hy.2, hρ.1])
  have hSo : IsOpen {y : EuclideanSpace ℝ (Fin 4) | ρ / 2 < ‖y‖ ∧ ‖y‖ < 5 * ρ / 6} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hSo' : IsOpen (shell p ρ) :=
    hp.isOpen_image_val hSo (hsub.trans (ball_subset_ball hρ.2.le))
  have hSK : shell p ρ ⊆ (fun y => (p y : M)) '' closedBall 0 (5 * R / 6) :=
    image_mono fun y hy => mem_closedBall_zero_iff.2 (by linarith [hy.2, hρ.2])
  have hSk : shell p ρ ⊆ T.source k := image_subset_iff.2 fun y _ => (p y).2
  -- a section which is constant in the gauge
  set q : ℍ[ℝ] := F.turn k x₀ (v x₀)⁻¹
  have hq : ‖q‖ = 1 := by simp [q, (hv x₀ hx₀).2]
  set u : M → ℍ[ℝ] := F.ofPiece k fun _ => q
  have hu {x : M} (hx : x ∈ T.source k) : F.IsSmoothAt u x ∧ ‖u x‖ = 1 := by
    lift x to T.piece k using hx
    refine ⟨(MetricBundle.isSmoothAt_iff x.2).2 ((contMDiffAt_const (c := q)).congr_of_eventuallyEq
      ?_), (F.norm_ofPiece _ x).trans hq⟩
    filter_upwards [(T.isOpen_source k).mem_nhds x.2] with y hy using F.read_ofPiece _ ⟨y, hy⟩
  have hud {x : M} (hx : x ∈ shell p ρ) : ‖F.gradient u x‖ ≤ 2 * C := by
    have h1 (i : Fin 4) : ‖F.deriv i u x‖ ≤ C := by
      have h2 := hC x (hSK hx) i q
      lift x to T.piece k using hSk hx
      have h3 : (fun y : T.piece k => F.read k u y) = fun _ => q :=
        funext fun y => F.read_ofPiece _ y
      refine (MetricBundle.norm_deriv_le_add (hu x.2).1.isDiffAt i).trans ?_
      rw [h3]
      simp only [frameDeriv_fun_const, norm_zero, Finset.sum_const_zero, zero_add, u,
        F.read_ofPiece]
      rwa [hq, mul_one] at h2
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_iff.2 ⟨by positivity, (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h1 i) 2).trans_eq ?_⟩
    simp
    ring
  refine ⟨v * u, fun x hx => ⟨isSmoothAt_mul (hv x hx).1 (hu (hSk hx)).1, ?_⟩, ?_, ?_⟩
  · rw [Pi.mul_apply, norm_mul, (hv x hx).2, (hu (hSk hx)).2, one_mul]
  · have h1 : u x₀ = (v x₀)⁻¹ := (F.ofPiece_apply _ ⟨x₀, hSk hx₀⟩).trans
      ((F.turn k x₀).symm_apply_apply _)
    rw [Pi.mul_apply, h1, mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [(hv x₀ hx₀).2]))]
  · have h1 : AEStronglyMeasurable (fun x => ‖F.gaugeTransform v A x‖)
        (T.volume.restrict (shell p ρ)) :=
      ContinuousOn.aestronglyMeasurable (fun x hx => (hA.isSmoothAt_gaugeTransform
        (eventually_of_mem (hSo'.mem_nhds hx) hv)).1.continuousAt_norm.continuousWithinAt)
          hSo'.measurableSet
    have h2 : eLpNorm (fun _ : M => 2 * C) 5 (T.volume.restrict (shell p ρ)) ≤
        ENNReal.ofReal (2 * C * c * ρ ^ (4 / 5 : ℝ)) := by
      have h3 : T.volume (shell p ρ) ≤
          ENNReal.ofReal (ρ ^ 4) * (2 * volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
        refine (hp.volume_image_val_le hSo.measurableSet
          (hsub.trans (ball_subset_ball hρ.2.le))).trans ((mul_le_mul' le_rfl
            (measure_mono hsub)).trans_eq ?_)
        rw [Measure.addHaar_ball _ _ hρ.1.le, finrank_euclideanSpace_fin]
        ring
      have h4 : ENNReal.ofReal (ρ ^ 4) ^ (1 / 5 : ℝ) = ENNReal.ofReal (ρ ^ (4 / 5 : ℝ)) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul hρ.1.le]
        norm_num
      have h5 : (2 * volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)) ^ (1 / 5 : ℝ) =
          ENNReal.ofReal c := by
        rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num),
          ENNReal.ofReal_toReal]
        exact ENNReal.mul_ne_top (by simp) measure_ball_lt_top.ne
      have h6 : ENNReal.ofReal (2 * C * c * ρ ^ (4 / 5 : ℝ)) =
          ENNReal.ofReal (2 * C) * (ENNReal.ofReal (ρ ^ (4 / 5 : ℝ)) * ENNReal.ofReal c) := by
        have := hρ.1.le
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        ring_nf
      rw [eLpNorm_const' _ (by norm_num) (by norm_num), Measure.restrict_apply_univ,
        ENNReal.toReal_ofNat, Real.enorm_of_nonneg (by positivity), h6, ← h4, ← h5,
        ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      gcongr
    refine (eLpNorm_mono_ae ?_).trans ((eLpNorm_add_le h1 aestronglyMeasurable_const
      (by norm_num)).trans (add_le_add (eLpNorm_norm _).le h2))
    filter_upwards [ae_restrict_mem hSo'.measurableSet] with x hx
    exact ((norm_gaugeTransform_mul_le (hv x hx).1.isDiffAt (hv x hx).2 (hu (hSk hx)).1.isDiffAt
      (hu (hSk hx)).2).trans (add_le_add le_rfl (hud hx))).trans (le_abs_self _)

end FurtherProofs.InstantonKnot.QuaternionBundle
