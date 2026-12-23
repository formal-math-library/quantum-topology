/-
Gauges outside of small holes in an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.PointPatch
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.ShellGauge

/-!
# Gauges outside of small holes in an orbifold

A gauge on a small shell about a point of an orbifold is continued along the rays away from the
point.

## Main results

* `FurtherProofs.Orbifold.IsLinearChart.exists_gauge_outside`: the gauge on the manifold over the
  orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_gauge_hole`: the gauge on the orbifold, if there
  is little energy outside of the hole.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Metric MeasureTheory Filter
open FurtherProofs.InstantonKnot.QuaternionBundle (shell)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace PropertyP

/-- A smooth map which contracts the outside of a ball to a shell along the rays. -/
private theorem exists_retraction {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ g : ℝ → ℝ, (∀ t, ρ / 2 < t → ρ / 2 < g t ∧ g t < 5 * ρ / 6) ∧
      (∀ t ≤ 3 * ρ / 4, g t = t) ∧
      ∀ y : V, y ≠ 0 → ContDiffAt ℝ ∞ (fun y => (g ‖y‖ / ‖y‖) • y) y := by
  set g : ℝ → ℝ := fun t =>
    t + (4 * ρ / 5 - t) * Real.smoothTransition ((t - 3 * ρ / 4) * (20 / ρ)) with hg
  have h1 {t : ℝ} (ht : t ≤ 3 * ρ / 4) : g t = t := by
    rw [hg]
    dsimp only
    rw [Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith)
      (by positivity)), mul_zero, add_zero]
  refine ⟨g, fun t ht => ?_, fun t ht => h1 ht, fun y hy => ?_⟩
  · rcases le_total t (3 * ρ / 4) with h2 | h2
    · rw [h1 h2]
      exact ⟨ht, by linarith⟩
    have h3 := Real.smoothTransition.nonneg ((t - 3 * ρ / 4) * (20 / ρ))
    have h4 := Real.smoothTransition.le_one ((t - 3 * ρ / 4) * (20 / ρ))
    rcases le_total t (4 * ρ / 5) with h5 | h5
    · simp only [hg]
      constructor <;> nlinarith
    · have h6 : 1 ≤ (t - 3 * ρ / 4) * (20 / ρ) := by
        rw [mul_div_assoc', le_div_iff₀ hρ]
        linarith
      simp only [hg, Real.smoothTransition.one_of_one_le h6]
      constructor <;> linarith
  · have h2 : ContDiffAt ℝ ∞ (fun y : V => ‖y‖) y := contDiffAt_norm ℝ hy
    have h3 : ContDiff ℝ ∞ g := contDiff_id.add ((contDiff_const.sub contDiff_id).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).mul contDiff_const)))
    exact ((h3.contDiffAt.comp y h2).div h2 (norm_ne_zero_iff.2 hy)).smul contDiffAt_id

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] {T : MetricFrame I X 4}
  {k : T.cover.Index} {p : EuclideanSpace ℝ (Fin 4) → T.cover.piece k}
  {r : T.cover.piece k → EuclideanSpace ℝ (Fin 4)} {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}

/-- **Gauges on shells continue outwards.** -/
theorem IsLinearChart.exists_gauge_outside (h : IsLinearChart T k p r R θ s L)
    (F : QuaternionBundle T) {ρ δ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) {w : Cover I X → ℍ[ℝ]}
    (hw : ∀ z ∈ shell p ρ, F.onCover.IsSmoothAt w z ∧ ‖w z‖ = 1)
    (hm : ∀ m ∈ s, ∀ z ∈ shell p ρ, ‖F.along m w z - w z‖ ≤ δ) :
    ∃ v : Cover I X → ℍ[ℝ],
      (∀ y ∈ ball 0 R, ρ / 2 < ‖y‖ → F.onCover.IsSmoothAt v (p y) ∧ ‖v (p y)‖ = 1) ∧
      (∀ y, ρ / 2 < ‖y‖ → ‖y‖ ≤ 3 * ρ / 4 → v (p y) = w (p y)) ∧
      ∀ m ∈ s, ∀ y ∈ ball 0 R, ρ / 2 < ‖y‖ → (p y : Cover I X) ∈ regular →
        ‖v (move m (p y)) - v (p y)‖ ≤ δ := by
  obtain ⟨u, C, hu, hC⟩ := h.exists_gauge F
  obtain ⟨g, hg, hg1, hgs⟩ := exists_retraction (V := EuclideanSpace ℝ (Fin 4)) hρ
  set G : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y => (g ‖y‖ / ‖y‖) • y with hG
  have hu0 {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 R) : u y ≠ 0 :=
    norm_ne_zero_iff.1 (by simp [(hu y hy).2])
  have hui {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 R) :
      ContDiffAt ℝ ∞ (fun y => (u y)⁻¹) y :=
    (contMDiffAt_inv (hu y hy).1.contMDiffAt (hu0 hy)).contDiffAt
  have hLR {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 R) (m : Move I X) :
      L m y ∈ ball 0 R := by
    simpa using hy
  -- the values of sections in the gauge at corresponding points
  have key {m : Move I X} (hms : m ∈ s) {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 R)
      (hyr : (p y : Cover I X) ∈ regular) (a b : ℍ[ℝ]) :
      ‖(u (L m y))⁻¹ * F.cover.turn k (p (L m y)) a * u (L m y) -
        C m ((u y)⁻¹ * F.cover.turn k (p y) b * u y)‖ = ‖a - b‖ := by
    rw [← hC m hms y hy hyr, ← sub_mul, ← mul_sub, ← map_sub, norm_mul, norm_mul, norm_inv,
      (hu _ (hLR hy m)).2, LinearIsometryEquiv.norm_map, inv_one, one_mul, mul_one]
  -- the retraction
  have hGn {y : EuclideanSpace ℝ (Fin 4)} (hy : ρ / 2 < ‖y‖) : ‖G y‖ = g ‖y‖ := by
    have h1 : 0 < ‖y‖ := by linarith
    have h2 : 0 < g ‖y‖ := by linarith [(hg _ hy).1]
    simp only [hG]
    rw [norm_smul, norm_div, norm_norm, Real.norm_of_nonneg h2.le, div_mul_cancel₀ _ h1.ne']
  have hGS {y : EuclideanSpace ℝ (Fin 4)} (hy : ρ / 2 < ‖y‖) :
      ρ / 2 < ‖G y‖ ∧ ‖G y‖ < 5 * ρ / 6 := by
    rw [hGn hy]
    exact hg _ hy
  have hSR {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ < 5 * ρ / 6) : y ∈ ball 0 R :=
    mem_ball_zero_iff.2 (by linarith)
  have hGL (m : Move I X) (y : EuclideanSpace ℝ (Fin 4)) : G (L m y) = L m (G y) := by
    simp [hG]
  -- the gauge on the shell
  set v : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ] := fun y => (u y)⁻¹ * F.onCover.read k w (p y) * u y
    with hv
  have hv1 {y : EuclideanSpace ℝ (Fin 4)} (hy : ρ / 2 < ‖y‖) (hy' : ‖y‖ < 5 * ρ / 6) :
      ContDiffAt ℝ ∞ v y ∧ ‖v y‖ = 1 := by
    have h1 := hw (p y) ⟨y, ⟨hy, hy'⟩, rfl⟩
    have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : T.cover.piece k => F.onCover.read k w z) (p y) :=
      contMDiffAt_subtype_iff.2 ((InstantonKnot.MetricBundle.isSmoothAt_iff (p y).2).1 h1.1)
    have h3 : ContDiffAt ℝ ∞ (fun y => F.onCover.read k w (p y)) y :=
      contMDiffAt_iff_contDiffAt.1 (h2.comp y (h.contMDiffOn.contMDiffAt
        (isOpen_ball.mem_nhds (hSR hy'))))
    refine ⟨((hui (hSR hy')).mul h3).mul (hu y (hSR hy')).1, ?_⟩
    rw [hv]
    dsimp only
    rw [norm_mul, norm_mul, norm_inv, (hu y (hSR hy')).2, inv_one, one_mul, mul_one]
    exact (LinearIsometryEquiv.norm_map _ _).trans h1.2
  have hvm {m : Move I X} (hms : m ∈ s) {y : EuclideanSpace ℝ (Fin 4)} (hy : ρ / 2 < ‖y‖)
      (hy' : ‖y‖ < 5 * ρ / 6) : ‖v (L m y) - C m (v y)‖ ≤ δ := by
    have h1 : ContinuousAt (fun y => ‖v (L m y) - C m (v y)‖) y :=
      (((hv1 (by simpa using hy) (by simpa using hy')).1.continuousAt.comp
        (L m).continuous.continuousAt).sub ((C m).continuous.continuousAt.comp
          (hv1 hy hy').1.continuousAt)).norm
    have : (𝓝[{z ∈ ball 0 R | (p z : Cover I X) ∈ regular}] y).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.1 (h.subset_closure (hSR hy'))
    refine le_of_tendsto (h1.mono_left (nhdsWithin_le_nhds
      (s := {z ∈ ball 0 R | (p z : Cover I X) ∈ regular}))) ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (((isOpen_lt continuous_const continuous_norm).inter
        (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hy, hy'⟩)] with z hz hz'
    have h2 : (p z : Cover I X) ∈ shell p ρ := ⟨z, hz', rfl⟩
    refine (key hms hz.1 hz.2 _ _).trans_le ?_
    have h3 := hm m hms _ h2
    rwa [F.along_eq ⟨h.isUniformized.subset_source hms ⟨z, hz.1, rfl⟩, .inl hz.2⟩,
      ← h.apply_isometry hms hz.1] at h3
  -- the gauge outside
  set f : T.cover.piece k → ℍ[ℝ] := fun z => u (r z) * v (G (r z)) * (u (r z))⁻¹ with hf
  have hfp {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 R) :
      f (p y) = u y * v (G y) * (u y)⁻¹ := by
    rw [hf]
    dsimp only
    rw [h.left_inv y hy]
  have hread (y : EuclideanSpace ℝ (Fin 4)) :
      F.cover.turn k (p y) (F.onCover.ofPiece k f (p y)) = f (p y) :=
    F.onCover.read_ofPiece f (p y)
  refine ⟨F.onCover.ofPiece k f, fun y hy hy' => ⟨?_, ?_⟩, fun y hy hy' => ?_,
    fun m hms y hy hy' hyr => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ (fun y => u y * v (G y) * (u y)⁻¹) y :=
      ((hu y hy).1.mul ((hv1 (hGS hy').1 (hGS hy').2).1.comp y (hgs y (norm_pos_iff.1
        (by linarith))))).mul (hui hy)
    have h2 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ f (p y) :=
      ((h.left_inv y hy).symm ▸ h1.contMDiffAt : ContMDiffAt _ _ ∞ _ (r (p y))).comp (p y)
        (h.contMDiffOn_inv.contMDiffAt (h.isOpen_image.mem_nhds (mem_image_of_mem p hy)))
    refine (InstantonKnot.MetricBundle.isSmoothAt_iff (p y).2).2 (contMDiffAt_subtype_iff.1 ?_)
    exact h2.congr_of_eventuallyEq (.of_forall fun z => F.onCover.read_ofPiece f z)
  · rw [F.onCover.norm_ofPiece f, hfp hy, norm_mul, norm_mul, norm_inv, (hu y hy).2,
      (hv1 (hGS hy').1 (hGS hy').2).2]
    norm_num
  · have hyR := hSR (y := y) (by linarith)
    refine (F.cover.turn k (p y)).injective ((hread y).trans ?_)
    have h1 : G y = y := by
      simp only [hG]
      rw [hg1 _ hy', div_self (by linarith), one_smul]
    rw [hfp hyR, h1, hv]
    dsimp only
    rw [mul_assoc (u y)⁻¹, mul_inv_cancel_left₀ (hu0 hyR), mul_inv_cancel_right₀ (hu0 hyR)]
    rfl
  · have hLy := hLR hy m
    have h1 (z : EuclideanSpace ℝ (Fin 4)) (hz : z ∈ ball 0 R) :
        (u z)⁻¹ * F.cover.turn k (p z) (F.onCover.ofPiece k f (p z)) * u z = v (G z) := by
      rw [hread, hfp hz, mul_assoc (u z), inv_mul_cancel_left₀ (hu0 hz),
        inv_mul_cancel_right₀ (hu0 hz)]
    have h2 := key hms hy hyr (F.onCover.ofPiece k f (p (L m y))) (F.onCover.ofPiece k f (p y))
    rw [h1 _ hLy, h1 _ hy, hGL, h.apply_isometry hms hy] at h2
    exact h2.symm.trans_le (hvm hms (hGS hy').1 (hGS hy').2)

omit [I.Boundaryless] in
/-- The parts of the chart which the isometries keep. -/
theorem IsLinearChart.isUniformized_image (h : IsLinearChart T k p r R θ s L)
    {S : Set (EuclideanSpace ℝ (Fin 4))} (hS : IsOpen S) (hSR : S ⊆ ball 0 R)
    (hL : ∀ m ∈ s, MapsTo (L m) S S) : IsUniformized ((fun y => (p y : Cover I X)) '' S) s where
  isOpen := h.isOpen_image_val hS hSR
  subset_source hm := (image_mono hSR).trans (h.isUniformized.subset_source hm)
  mapsTo hm := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨L _ y, hL _ hm hy, h.apply_isometry hm (hSR hy)⟩
  surjOn hu := SurjOn.mono le_rfl (inter_subset_inter_left _ (image_mono hSR))
    (h.isUniformized.surjOn (image_mono hSR hu))
  injOn hu := h.isUniformized.injOn (image_mono hSR hu)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- **Gauges outside of small holes in an orbifold** in which a connection is small on a shell. -/
theorem IsLinearChart.exists_gauge_hole (h : IsLinearChart T k p r R θ s L) (F : QuaternionBundle T)
    {A : X → FormSpace} (hA : F.IsConnection A) {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R)
    {w : Cover I X → ℍ[ℝ]} (hw : ∀ z ∈ shell p ρ, F.onCover.IsSmoothAt w z ∧ ‖w z‖ = 1)
    (hm : ∀ m ∈ s, ∀ z ∈ shell p ρ, ‖F.along m w z - w z‖ ≤ 1 / 4) :
    ∃ v : X → ℍ[ℝ], (∀ y ∈ ball 0 R, ρ / 2 < ‖y‖ → F.IsSmoothAt v (proj (p y : Cover I X)) ∧
        ‖v (proj (p y : Cover I X))‖ = 1) ∧
      eLpNorm (F.gaugeTransform v A) 5 (T.volume.restrict
        ((fun y => proj (p y : Cover I X)) '' {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < 3 * ρ / 4})) ≤
          s.card * (2 * eLpNorm (F.onCover.gaugeTransform w (A ∘ proj)) 5
            (T.cover.volume.restrict (shell p ρ))) := by
  obtain ⟨f, hf, hfw, hfm⟩ := h.exists_gauge_outside F hρ hρR hw hm
  have hB : F.IsConnection (0 : X → FormSpace) := QuaternionBundle.isConnection_zero
  have h1 := h.isUniformized_image (S := ball 0 R ∩ {y | ρ / 2 < ‖y‖})
    (isOpen_ball.inter (isOpen_lt continuous_const continuous_norm)) inter_subset_left
      fun m _ y hy => by simpa using hy
  have h2 := h.isUniformized_image (S := {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < 3 * ρ / 4})
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
      (fun y hy => mem_ball_zero_iff.2 (by linarith [hy.2])) fun m _ y hy => by simpa using hy
  obtain ⟨v, hv, hvf⟩ := QuaternionBundle.exists_average (F := F) (A := A) (B := 0) h1 hA.2 hB.2
    (h := f) (by
      rintro _ ⟨y, hy, rfl⟩
      exact hf y hy.1 hy.2) (by
      rintro m hms _ ⟨y, hy, rfl⟩ hyr
      exact hfm m hms y hy.1 hy.2 hyr)
  refine ⟨v, fun y hy hy' => hv _ ⟨_, ⟨y, ⟨hy, hy'⟩, rfl⟩, rfl⟩, ?_⟩
  have h3 := QuaternionBundle.eLpNorm_le_of_average (F := F) (p := 5) h2 hA hB (w := v) (h := f)
    ?_ ?_ ?_ (by norm_num)
  · rw [sub_zero, image_image] at h3
    refine h3.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl ?_))
    refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem h2.isOpen.measurableSet ?_)).trans_le
      (eLpNorm_mono_measure _ (Measure.restrict_mono (image_mono
        (fun y hy => ⟨hy.1, hy.2.trans (by linarith)⟩ :
          {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < 3 * ρ / 4} ⊆ {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < 5 * ρ / 6})) le_rfl))
    intro z hz
    rw [Pi.zero_apply, sub_zero]
    refine InstantonKnot.QuaternionBundle.gaugeTransform_congr ?_
    filter_upwards [h2.isOpen.mem_nhds hz]
    rintro _ ⟨y, hy, rfl⟩
    exact hfw y hy.1 hy.2.le
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hv _ ⟨_, ⟨y, ⟨mem_ball_zero_iff.2 (by linarith [hy.2]), hy.1⟩, rfl⟩, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hf y (mem_ball_zero_iff.2 (by linarith [hy.2])) hy.1
  · rintro _ ⟨y, hy, rfl⟩ hyr
    exact hvf _ ⟨y, ⟨mem_ball_zero_iff.2 (by linarith [hy.2]), hy.1⟩, rfl⟩ hyr

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A : X → FormSpace}

/-- **The energy on the manifold over an orbifold** is that of the orbifold, counted with the number
of the moves. -/
theorem setLIntegral_energyDensity_comp_proj_le (hA : F.IsConnection A) {W : Set (Cover I X)}
    (hW : IsUniformized W s) {B : Set X} (hB : MeasurableSet B) :
    ∫⁻ z in W ∩ proj ⁻¹' B, ENNReal.ofReal (F.onCover.energyDensity (A ∘ proj) z) ∂T.cover.volume ≤
      s.card * ∫⁻ x in B, ENNReal.ofReal (F.energyDensity A x) ∂T.volume := by
  have h1 : (T.cover.volume.restrict (W ∩ proj ⁻¹' B)).map proj ≤
      (s.card : ℝ≥0∞) • T.volume.restrict B := by
    rw [inter_comm, ← Measure.restrict_restrict (hB.preimage continuous_proj.measurable),
      ← Measure.restrict_map continuous_proj.measurable hB, T.map_restrict_of_isUniformized hW,
      Measure.restrict_smul, Measure.restrict_restrict hB]
    exact Measure.le_iff.2 fun C _ => mul_le_mul' le_rfl
      (Measure.restrict_mono inter_subset_left le_rfl C)
  simp only [energyDensity_proj (hA.1.isDiffAt _)]
  rw [← lintegral_map (f := fun x => ENNReal.ofReal (F.energyDensity A x))
    (continuous_energyDensity hA).measurable.ennreal_ofReal continuous_proj.measurable]
  refine (lintegral_mono' h1 le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul]

/-- **Gauges outside of small holes in an orbifold** in which connections with little energy on
annuli are small on a shell. -/
theorem exists_gauge_hole [T2Space X] {x : X} (hx : ¬IsClopenOnStrata I {x}) {N : Set X}
    (hN : N ∈ 𝓝 x) {κ : Type*} {l : Filter κ} {A : κ → X → FormSpace}
    (hA : ∀ n, F.IsConnection (A n))
    (hann : ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hΛ : ∀ ν > 0, ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l, ∀ z ∈ V \ W, ∀ i,
      ‖F.selfDualCurvature (A n) i z‖ ≤ Λ + ν * √(F.energyDensity (A n) z)) :
    ∃ (k : T.cover.Index) (p : EuclideanSpace ℝ (Fin 4) → T.cover.piece k)
      (r : T.cover.piece k → EuclideanSpace ℝ (Fin 4)) (R θ : ℝ) (s : Finset (Move I X))
      (L : Move I X → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)),
      IsLinearChart T k p r R θ s L ∧ θ ≤ 1 / 8 ∧ (p 0 : Cover I X) = lift x ∧
      (∀ y ∈ ball 0 R, proj (p y : Cover I X) ∈ N) ∧
      ∃ K ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ R ∧ ∀ ρ ∈ Ioo 0 ρ₀, ∀ᶠ n in l, ∃ v : X → ℍ[ℝ],
        (∀ y ∈ ball 0 R, ρ / 2 < ‖y‖ → F.IsSmoothAt v (proj (p y : Cover I X)) ∧
          ‖v (proj (p y : Cover I X))‖ = 1) ∧
        eLpNorm (F.gaugeTransform v (A n)) 5 (T.volume.restrict
          ((fun y => proj (p y : Cover I X)) '' {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < 3 * ρ / 4})) ≤
            ENNReal.ofReal (K * ρ ^ (3 / 10 : ℝ)) := by
  set k := T.cover.index (lift x)
  obtain ⟨θ₀, ν, hθ₀, hν, hshell⟩ :=
    InstantonKnot.QuaternionBundle.exists_gauge_shell F.onCover k
  have hNx : proj ⁻¹' N ∈ 𝓝 (lift x : Cover I X) :=
    continuous_proj.continuousAt.preimage_mem_nhds (by rwa [proj_lift])
  obtain ⟨p, r, R, s, L, h, hp0, hpN⟩ := T.exists_isLinearChart (T.cover.mem_source_index (lift x))
    hNx (lt_min hθ₀ (by norm_num : (0 : ℝ) < 1 / 8))
  refine ⟨k, p, r, R, _, s, L, h, min_le_right _ _, hp0, fun y hy => hpN ⟨y, hy, rfl⟩, ?_⟩
  have hps : ∀ m ∈ s, move m (p 0 : Cover I X) = p 0 := fun m hm => by
    rw [← h.apply_isometry hm (mem_ball_self h.pos), map_zero]
  have hpx : proj (p 0 : Cover I X) = x := by rw [hp0, proj_lift]
  have h0 : (p 0 : Cover I X) ∈ (fun z => (p z : Cover I X)) '' ball 0 R :=
    ⟨0, mem_ball_self h.pos, rfl⟩
  have hs : (0 : ℝ) < s.card := by
    obtain ⟨m, hm, -⟩ := h.isUniformized.surjOn h0 ⟨h0, rfl⟩
    exact_mod_cast Finset.card_pos.2 ⟨m, hm⟩
  have hpV {V : Set X} (hV : V ∈ 𝓝 x) : proj ⁻¹' interior V ∈ 𝓝 (p 0 : Cover I X) :=
    continuous_proj.continuousAt.preimage_mem_nhds (by rwa [hpx, interior_mem_nhds])
  -- the hypotheses on the manifold
  have hann' : ∀ ε > 0, ∃ V ∈ 𝓝 (p 0 : Cover I X), ∀ W ∈ 𝓝 (p 0 : Cover I X), ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.onCover.energyDensity (A n ∘ proj) y) ∂T.cover.volume ≤
        ENNReal.ofReal ε := fun ε hε => by
    obtain ⟨V, hV, hVW⟩ := hann (ε / s.card) (div_pos hε hs)
    refine ⟨_, inter_mem (h.isUniformized.isOpen.mem_nhds h0) (hpV hV), fun W hW => ?_⟩
    obtain ⟨U, hU, hxU, hUW⟩ := h.isUniformized.exists_preimage_subset h0 hps hW
    filter_upwards [hVW U (hU.mem_nhds (hpx ▸ hxU))] with n hn
    refine (lintegral_mono_set (t := (fun z => (p z : Cover I X)) '' ball 0 R ∩
      proj ⁻¹' (interior V \ U)) fun z hz => ⟨hz.1.1, hz.1.2, fun hzU => hz.2 (hUW ⟨hz.1.1, hzU⟩)⟩
      ).trans ((setLIntegral_energyDensity_comp_proj_le (hA n) h.isUniformized
        (isOpen_interior.measurableSet.diff hU.measurableSet)).trans ?_)
    refine (mul_le_mul' le_rfl ((lintegral_mono_set
      (sdiff_subset_sdiff_left interior_subset)).trans hn)).trans_eq ?_
    rw [ENNReal.ofReal_div_of_pos hs, ENNReal.ofReal_natCast]
    exact ENNReal.mul_div_cancel (by exact_mod_cast hs.ne') (by simp)
  obtain ⟨Λ, V, hV, hVn⟩ := hΛ ν hν
  obtain ⟨K₁, ρ₁, hρ₁, hρR₁, h1⟩ := hshell h.toIsFrameChart (min_le_left _ _)
    (fun n => isConnection_comp_proj_iff.2 (hA n)) hann' (Λ := Λ)
    (inter_mem (h.isUniformized.isOpen.mem_nhds h0) (hpV hV)) fun y hy hyp => by
      have h1 : proj y ≠ x := fun h1 => by
        obtain ⟨m, hm, hmy⟩ := h.isUniformized.surjOn h0 ⟨hy.1, h1.trans hpx.symm⟩
        exact hyp (hmy.symm.trans (hps m hm))
      obtain ⟨U, W, hU, hW, hyU, hxW, hUW⟩ := t2_separation h1
      refine ⟨_, ((isOpen_interior.inter hU).preimage continuous_proj).mem_nhds ⟨hy.2, hyU⟩,
        (hVn W (hW.mem_nhds hxW)).mono fun n hn z hz i => ?_⟩
      rw [selfDualCurvature_proj ((hA n).1.isDiffAt _), energyDensity_proj ((hA n).1.isDiffAt _)]
      exact hn _ ⟨interior_subset hz.1, disjoint_left.1 hUW hz.2⟩ i
  -- a point which the moves keep
  obtain ⟨_, ⟨z, hz, rfl⟩, hzm, hzx⟩ := exists_fixed_of_not_isClopenOnStrata hx (hp0.subst h0)
    h.isUniformized (hp0.subst (motive := fun u => ∀ m ∈ s, move m u = u) hps)
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hzx hpx
  have hLz (m) (hm : m ∈ s) : L m z = z := by
    have h2 : p (L m z) = p z := Subtype.ext ((h.apply_isometry hm hz).trans (hzm m hm))
    exact (h.left_inv _ (by simpa using hz)).symm.trans ((congrArg r h2).trans (h.left_inv z hz))
  obtain ⟨K₂, ρ₂, hK₂, hρ₂, hρR₂, h2⟩ := h.exists_gauge_shell (min_le_right _ _) F
    (e := ‖z‖⁻¹ • z)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)])
    fun m hm => by rw [map_smul, hLz m hm]
  -- small radii
  have h3 : ∀ᶠ ρ in 𝓝 (0 : ℝ), K₂ * (ρ ^ (1 / 5 : ℝ) * (|K₁| * ρ ^ (3 / 10 : ℝ)) + ρ) < 1 / 4 := by
    have h4 : ContinuousAt
        (fun ρ : ℝ => K₂ * (ρ ^ (1 / 5 : ℝ) * (|K₁| * ρ ^ (3 / 10 : ℝ)) + ρ)) 0 :=
      continuousAt_const.mul (((Real.continuousAt_rpow_const _ _ (.inr (by norm_num))).mul
        (continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inr (by norm_num))))).add
          continuousAt_id)
    refine h4.eventually_lt continuousAt_const ?_
    norm_num
  obtain ⟨ρ₃, hρ₃, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  refine ⟨s.card * (2 * (|K₁| + K₂)), min (min ρ₁ ρ₂) (min ρ₃ 1), by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans hρR₁), fun ρ hρ => ?_⟩
  simp only [mem_Ioo, lt_min_iff] at hρ
  obtain ⟨hρ, ⟨hρ1, hρ2⟩, hρ3, hρ4⟩ := hρ
  filter_upwards [h1 ρ ⟨hρ, hρ1⟩] with n ⟨v, hv, hvn⟩
  have hδ : 0 ≤ |K₁| * ρ ^ (3 / 10 : ℝ) := by positivity
  obtain ⟨w, hw, hwn, hwm⟩ := h2 ρ ⟨hρ, hρ2⟩ (hA n) hδ hv
    (hvn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _)
      (by positivity))))
  obtain ⟨v', hv', hvn'⟩ := h.exists_gauge_hole F (hA n) hρ (hρ1.le.trans hρR₁) hw
    fun m hm z hz => (hwm m hm z hz).trans (h4 ρ (by simpa [abs_of_pos hρ] using hρ3)).le
  refine ⟨v', hv', hvn'.trans ((mul_le_mul' le_rfl (mul_le_mul' le_rfl hwn)).trans ?_)⟩
  have h5 : |K₁| * ρ ^ (3 / 10 : ℝ) + K₂ * ρ ^ (4 / 5 : ℝ) ≤ (|K₁| + K₂) * ρ ^ (3 / 10 : ℝ) := by
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hρ hρ4.le (by norm_num)) hK₂)
  have h6 := ENNReal.ofReal_le_ofReal h5
  rw [mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, mul_assoc,
    ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
  exact mul_le_mul' le_rfl (mul_le_mul' le_rfl h6)

end QuaternionBundle

end FurtherProofs.Orbifold
