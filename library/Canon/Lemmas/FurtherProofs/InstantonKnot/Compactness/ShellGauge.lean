/-
Gauges of a family of connections on small shells about a point where energy concentrates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.PointPatch
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FillFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ShellGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Puncture.ShellMorrey

/-!
# Shells about a bubble

Let the energy of a family of connections of a bundle concentrate at a point and nowhere else near
it.  On small shells about the point the connections have gauges in which they are small, and
sections of the endomorphisms whose derivatives are small are small there if they vanish somewhere.

## Main definitions

* `FurtherProofs.InstantonKnot.QuaternionBundle.shell p ρ`: the shell of radius `ρ`.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_gauge_shell`: the gauges.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_norm_le_shell`: Morrey's lemma on shells.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

open PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T}
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] {κ : Type*} {A : κ → M → FormSpace} {k : T.Index}

/-- The shell of radius `ρ` in the chart `p` of the domain of a gauge. -/
def shell (p : EuclideanSpace ℝ (Fin 4) → T.piece k) (ρ : ℝ) : Set M :=
  (fun y => (p y : M)) '' {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < 5 * ρ / 6}

omit [T2Space M] in
/-- Norms over the image of a set in the domain of a gauge. -/
theorem eLpNorm_image_piece {X W : Type*} [NormedAddCommGroup W] {p : X → T.piece k} {D : Set X}
    (hD : IsOpen (p '' D)) (f : M → W) (q : ℝ≥0∞) :
    eLpNorm f q (T.volume.restrict ((fun y => (p y : M)) '' D)) =
      eLpNorm (fun z : T.piece k => f z) q ((frameVolume (T.gaugeFrame k)).restrict (p '' D)) := by
  have hv : IsOpen ((Subtype.val : T.piece k → M) '' (p '' D)) :=
    (T.isOpen_source k).isOpenMap_subtype_val _ hD
  have h1 := eLpNorm_comp_val_piece T k f q hv.measurableSet
  rw [preimage_image_eq _ Subtype.val_injective, inter_eq_left.2] at h1
  · rw [h1, image_image]
  · rintro _ ⟨z, -, rfl⟩
    exact z.2

/-- **The transform of a connection** by a gauge on an open set in an adapted chart. -/
theorem eLpNorm_gaugeTransform_ofPiece_le {p : EuclideanSpace ℝ (Fin 4) → T.piece k}
    {r : T.piece k → EuclideanSpace ℝ (Fin 4)} {R θ : ℝ}
    (hp : IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R θ) (hθ : θ ≤ 1 / 8) {A : M → FormSpace}
    (hA : F.IsConnection A) {D : Set (EuclideanSpace ℝ (Fin 4))} (hD : IsOpen D)
    (hDR : D ⊆ ball 0 R) {u : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ]}
    (hu : ∀ y ∈ D, ContDiffAt ℝ ∞ u y ∧ ‖u y‖ = 1) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    (∀ y ∈ D, F.IsSmoothAt (F.ofPiece k (u ∘ r)) (p y) ∧ ‖F.ofPiece k (u ∘ r) (p y)‖ = 1) ∧
      eLpNorm (F.gaugeTransform (F.ofPiece k (u ∘ r)) A) q
          (T.volume.restrict ((fun y => (p y : M)) '' D)) ≤
        4 * eLpNorm (fun y => Local.components (Local.gaugeForm u
            (formPullback (T.isLocalFrameOn_gaugeFrame k) p (F.localForm k A)) y)) q
              (volume.restrict D) +
          eLpNorm (toForm (F.localForm k 0)) q
            ((frameVolume (T.gaugeFrame k)).restrict (p '' D)) := by
  set he := T.isLocalFrameOn_gaugeFrame k
  have hsc : SigmaCompactSpace (T.piece k) := T.sigmaCompactSpace_piece k
  set V := p '' D with hV
  have hVo : IsOpen V := hp.isOpen_image_of_subset hD hDR
  set w : M → ℍ[ℝ] := F.ofPiece k (u ∘ r)
  have hwr : (fun z : T.piece k => F.read k w z) = u ∘ r := funext fun z => F.read_ofPiece _ z
  have hur (z : T.piece k) (hz : z ∈ V) :
      ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (u ∘ r) z ∧ ‖(u ∘ r) z‖ = 1 := by
    obtain ⟨y, hy, rfl⟩ := hz
    have h1 := hp.left_inv y (hDR hy)
    exact ⟨(h1.symm ▸ (hu y hy).1.contMDiffAt : ContMDiffAt _ _ ∞ u (r (p y))).comp (p y)
      (hp.contMDiffOn_inv.contMDiffAt (hp.isOpen_image.mem_nhds (mem_image_of_mem p (hDR hy)))), by
        rw [Function.comp_apply, h1]
        exact (hu y hy).2⟩
  have hw (z : T.piece k) (hz : z ∈ V) : F.IsSmoothAt w z ∧ ‖w z‖ = 1 := by
    refine ⟨(MetricBundle.isSmoothAt_iff z.2).2 (contMDiffAt_subtype_iff.1 ?_),
      (F.norm_ofPiece _ z).trans (hur z hz).2⟩
    rw [hwr]
    exact (hur z hz).1
  refine ⟨fun y hy => hw _ (mem_image_of_mem p hy), ?_⟩
  set B := PropertyP.gaugeTransform (T.gaugeFrame k) (u ∘ r) (F.localForm k A) with hB
  have hlocal (z : T.piece k) (hz : z ∈ V) :
      ‖F.gaugeTransform w A z‖ = ‖toForm B z - toForm (F.localForm k 0) z‖ := by
    obtain ⟨h1, h2⟩ := hw z hz
    have h3 := norm_toForm_localForm_sub (F := F) (F.gaugeTransform w A) 0 z
    rw [Pi.zero_apply, sub_zero] at h3
    rw [← h3]
    congr 1
    ext i : 1
    rw [toForm_apply, Pi.sub_apply, Pi.sub_apply, PiLp.sub_apply, toForm_apply, toForm_apply,
      localForm_gaugeTransform h1.isDiffAt (norm_ne_zero_iff.1 (by simp [h2])), hwr]
  have hBm : AEStronglyMeasurable (toForm B) ((frameVolume (T.gaugeFrame k)).restrict V) :=
    (continuousOn_toForm_gaugeTransform he hVo hur
      (isConnection_iff.1 hA k)).aestronglyMeasurable hVo.measurableSet
  have h0 : F.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, by simp⟩
  have h0c : Continuous (toForm (F.localForm k 0)) := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => (isConnection_iff.1 h0 k i).1.continuous)
  rw [eLpNorm_image_piece (p := p) hVo]
  calc _ = eLpNorm (toForm B - toForm (F.localForm k 0)) q
          ((frameVolume (T.gaugeFrame k)).restrict V) :=
        eLpNorm_congr_norm_ae (ae_restrict_of_forall_mem hVo.measurableSet hlocal)
    _ ≤ eLpNorm (toForm B) q ((frameVolume (T.gaugeFrame k)).restrict V) +
          eLpNorm (toForm (F.localForm k 0)) q ((frameVolume (T.gaugeFrame k)).restrict V) :=
        eLpNorm_sub_le hBm h0c.aestronglyMeasurable hq
    _ ≤ _ := by
        refine add_le_add_left ((hp.eLpNorm_toForm_le hθ hD.measurableSet hDR hq hBm).trans_eq ?_) _
        congr 1
        refine eLpNorm_congr_ae (ae_restrict_of_forall_mem hD.measurableSet fun y hy => ?_)
        have h1 : (u ∘ r) ∘ p =ᶠ[𝓝 y] u := by
          filter_upwards [hD.mem_nhds hy] with z hz
          simp only [Function.comp_apply, hp.left_inv z (hDR hz)]
        beta_reduce
        rw [hB, formPullback_gaugeTransform ((hp.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds
          (hDR hy))).mdifferentiableAt (by simp))
          ((hur _ (mem_image_of_mem p hy)).1.mdifferentiableAt (by simp)), Local.gaugeForm,
          Local.gaugeForm, h1.fderiv_eq, h1.eq_of_nhds]

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- Bounded functions on small shells, in `L⁵`. -/
theorem exists_eLpNorm_image_shell_le {p : EuclideanSpace ℝ (Fin 4) → T.piece k}
    {r : T.piece k → EuclideanSpace ℝ (Fin 4)} {R θ : ℝ}
    (hp : IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R θ) {V : Type*} [NormedAddCommGroup V]
    {f : T.piece k → V} (hf : Continuous f) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ρ, 0 < ρ → ρ ≤ R / 2 →
      (∀ y, ‖y‖ < 5 * ρ / 6 → ‖f (p y)‖ ≤ C) ∧
        eLpNorm f 5 ((frameVolume (T.gaugeFrame k)).restrict
          (p '' {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < 5 * ρ / 6})) ≤ ENNReal.ofReal (C * ρ ^ (4 / 5 : ℝ)) := by
  have hR := hp.pos
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4))
    (R / 2)).image_of_continuousOn (hp.contMDiffOn.continuousOn.mono
      (closedBall_subset_ball (half_lt_self hR)))).exists_bound_of_continuousOn hf.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans
    (hC _ (mem_image_of_mem p (mem_closedBall_self (half_pos hR).le)))
  set v : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal
  refine ⟨C * (1 + (2 * v) ^ (1 / 5 : ℝ)), by positivity, fun ρ hρ hρR => ?_⟩
  have hb (y : EuclideanSpace ℝ (Fin 4)) (hy : ‖y‖ < 5 * ρ / 6) : ‖f (p y)‖ ≤ C :=
    hC _ (mem_image_of_mem p (mem_closedBall_zero_iff.2 (by linarith)))
  refine ⟨fun y hy => (hb y hy).trans (le_mul_of_one_le_right hC0 (le_add_of_nonneg_right
    (by positivity))), ?_⟩
  set D : Set (EuclideanSpace ℝ (Fin 4)) := {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < 5 * ρ / 6}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hDb : D ⊆ ball 0 ρ := fun y hy => mem_ball_zero_iff.2 (by linarith [hy.2])
  have hDR : D ⊆ ball 0 R := hDb.trans (ball_subset_ball (by linarith))
  have hvol : frameVolume (T.gaugeFrame k) (p '' D) ≤ ENNReal.ofReal (2 * v * ρ ^ 4) := by
    refine (hp.frameVolume_image_le hD.measurableSet hDR).1.trans ?_
    rw [mul_assoc, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
    refine mul_le_mul_right ((measure_mono hDb).trans_eq ?_) _
    rw [Measure.addHaar_ball _ _ hρ.le, finrank_euclideanSpace_fin, mul_comm,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  refine (eLpNorm_le_of_ae_bound (C := C) ?_).trans ?_
  · refine ae_restrict_of_forall_mem (hp.isOpen_image_of_subset hD hDR).measurableSet ?_
    rintro _ ⟨y, hy, rfl⟩
    exact hb y hy.2
  · rw [Measure.restrict_apply_univ, ENNReal.toReal_ofNat, mul_comm]
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow hvol (by norm_num)) _).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (2 * v * ρ ^ 4) ^ (5 : ℝ)⁻¹ = (2 * v) ^ (1 / 5 : ℝ) * ρ ^ (4 / 5 : ℝ) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
      norm_num
    rw [h1, mul_assoc]
    gcongr
    exact le_add_of_nonneg_left zero_le_one

/-- **Gauges on shells about a bubble.**  The energy of a family of connections may concentrate at
the centre of an adapted chart, but nowhere else near it, and the self-dual curvature is bounded off
the centre, up to a small part of the curvature.  On small shells the connections have gauges in
which they are small. -/
theorem exists_gauge_shell (F : QuaternionBundle T) (k : T.Index) : ∃ θ₀ ν : ℝ, 0 < θ₀ ∧ 0 < ν ∧
    ∀ {κ : Type*} {l : Filter κ} {A : κ → M → FormSpace} {p : EuclideanSpace ℝ (Fin 4) → T.piece k}
      {r : T.piece k → EuclideanSpace ℝ (Fin 4)} {R θ Λ : ℝ} {N : Set M},
      IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R θ → θ ≤ θ₀ → (∀ n, F.IsConnection (A n)) →
      (∀ ε > 0, ∃ V ∈ 𝓝 (p 0 : M), ∀ W ∈ 𝓝 (p 0 : M), ∀ᶠ n in l,
        ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε) →
      N ∈ 𝓝 (p 0 : M) → (∀ y ∈ N, y ≠ p 0 → ∃ V ∈ 𝓝 y, ∀ᶠ n in l, ∀ z ∈ V, ∀ i,
        ‖F.selfDualCurvature (A n) i z‖ ≤ Λ + ν * √(F.energyDensity (A n) z)) →
      ∃ K ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ R ∧ ∀ ρ ∈ Ioo 0 ρ₀, ∀ᶠ n in l, ∃ v : M → ℍ[ℝ],
        (∀ x ∈ shell p ρ, F.IsSmoothAt v x ∧ ‖v x‖ = 1) ∧
          eLpNorm (F.gaugeTransform v (A n)) 5 (T.volume.restrict (shell p ρ)) ≤
            ENNReal.ofReal (K * ρ ^ (3 / 10 : ℝ)) := by
  set he := T.isLocalFrameOn_gaugeFrame k
  obtain ⟨θ₀, ν, hθ₀, hν, hmain⟩ :=
    exists_shell_gauge (q := (1 : TrivialGroup (T.piece k) → ℍ[ℝ])) he
  refine ⟨min θ₀ (1 / 8), ν / 2, by positivity, by positivity, ?_⟩
  intro κ l A p r R θ Λ N hp hθ hA hE hN hΛ
  have hR := hp.pos
  -- the self-dual curvature
  have hΛ' : ∃ Λ : ℝ, ∃ V ∈ 𝓝 (p 0), ∀ W ∈ 𝓝 (p 0), ∀ᶠ n in l, ∀ y ∈ V \ W, ∀ i,
      ‖PropertyP.selfDualCurvature he (F.localForm k (A n)) i y‖ ≤
        Λ + ν * √(PropertyP.energyDensity he (F.localForm k (A n)) y) := by
    obtain ⟨t, ht, htN⟩ := Metric.mem_nhds_iff.1 ((hp.contMDiffOn.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_self hR))).preimage_mem_nhds
        (continuous_subtype_val.continuousAt.preimage_mem_nhds hN))
    set s := min t R / 2 with hs
    have hs0 : 0 < s := by positivity
    have hst : closedBall (0 : EuclideanSpace ℝ (Fin 4)) s ⊆ ball 0 t :=
      closedBall_subset_ball (by linarith [min_le_left t R])
    have hsR : closedBall (0 : EuclideanSpace ℝ (Fin 4)) s ⊆ ball 0 R :=
      closedBall_subset_ball (by linarith [min_le_right t R])
    refine ⟨2 * Λ, p '' closedBall 0 s, mem_of_superset (hp.image_ball_mem_nhds hs0
      (by linarith [min_le_right t R])) (image_mono ball_subset_closedBall), fun W hW => ?_⟩
    have hc : IsCompact (p '' closedBall 0 s \ interior W) := ((isCompact_closedBall _ _
      ).image_of_continuousOn (hp.contMDiffOn.continuousOn.mono hsR)).diff isOpen_interior
    refine (eventually_forall_of_isCompact (l := l) (p := fun n (y : T.piece k) => ∀ i,
      ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ν / 2 * √(F.energyDensity (A n) y)) hc ?_).mono
        fun n hn y hy i => ?_
    · rintro _ ⟨⟨y, hy, rfl⟩, hyW⟩
      obtain ⟨V, hV, hVn⟩ := hΛ (p y) (htN (hst hy)) fun h =>
        hyW (Subtype.ext h ▸ mem_interior_iff_mem_nhds.2 hW)
      exact ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds hV,
        hVn.mono fun n hn z hz => hn z hz⟩
    · refine (norm_selfDualCurvature_localForm_le (hA n) (hn y ⟨hy.1, fun h =>
        hy.2 (interior_subset h)⟩) i).trans_eq ?_
      rw [energyDensity_localForm ((hA n).1.isDiffAt _)]
      ring
  -- the energy
  have hE' : ∀ ε > 0, ∃ V ∈ 𝓝 (p 0), ∀ W ∈ 𝓝 (p 0), ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (PropertyP.energyDensity he (F.localForm k (A n)) y)
        ∂frameVolume (T.gaugeFrame k) ≤ ENNReal.ofReal ε := fun ε hε => by
    obtain ⟨V, hV, hVε⟩ := hE ε hε
    refine ⟨Subtype.val ⁻¹' interior V, continuous_subtype_val.continuousAt.preimage_mem_nhds
      (interior_mem_nhds.2 hV), fun W hW => ?_⟩
    set W' := interior (Subtype.val '' W) with hW'
    have h1 : W' ∈ 𝓝 (p 0 : M) :=
      interior_mem_nhds.2 ((T.isOpen_source k).isOpenEmbedding_subtypeVal.image_mem_nhds.2 hW)
    have h2 : Subtype.val ⁻¹' interior V \ W ⊆ Subtype.val ⁻¹' (interior V \ W') :=
      fun y hy => ⟨hy.1, fun h => hy.2 (by
        obtain ⟨z, hz, hzy⟩ := interior_subset h
        exact Subtype.ext hzy ▸ hz)⟩
    filter_upwards [hVε W' h1] with n hn
    exact (lintegral_mono_set h2).trans ((setLIntegral_energyDensity_localForm (hA n) k
      (isOpen_interior.measurableSet.diff isOpen_interior.measurableSet)).trans_le
        ((lintegral_mono_set (inter_subset_left.trans (sdiff_subset_sdiff_left
          interior_subset))).trans hn))
  obtain ⟨K, ρ₀, hρ₀, hK⟩ := hmain hp (hθ.trans (min_le_left _ _))
    (A := fun n => F.localForm k (A n)) (fun n => isConnection_iff.1 (hA n) k) hΛ' hE'
  -- the reference connection
  have h0 : F.IsConnection 0 := ⟨MetricBundle.isSmooth_zero, by simp⟩
  obtain ⟨C, hC0, hC⟩ := exists_eLpNorm_image_shell_le hp (f := toForm (F.localForm k 0))
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (isConnection_iff.1 h0 k i).1.continuous))
  refine ⟨8 * |K| + C, min ρ₀ (min (R / 2) 1), by positivity,
    (min_le_right _ _).trans ((min_le_left _ _).trans (half_le_self hR.le)), fun ρ hρ => ?_⟩
  obtain ⟨hρ0, h1⟩ := hρ
  obtain ⟨hρρ₀, h2⟩ := lt_min_iff.1 h1
  obtain ⟨hρR, hρ1⟩ := lt_min_iff.1 h2
  have hD : IsOpen {y : EuclideanSpace ℝ (Fin 4) | ρ / 2 < ‖y‖ ∧ ‖y‖ < 5 * ρ / 6} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [hK ρ ⟨hρ0, hρρ₀⟩] with n ⟨v, hv, hv5⟩
  obtain ⟨h3, h4⟩ := eLpNorm_gaugeTransform_ofPiece_le (F := F) hp (hθ.trans (min_le_right _ _))
    (hA n) hD (fun y hy => mem_ball_zero_iff.2 (by linarith [hy.2])) (fun y hy => hv y hy.1 hy.2)
    (q := 5) (by norm_num)
  refine ⟨F.ofPiece k (v ∘ r), ?_, h4.trans ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact h3 y hy
  have h5 (a : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]) : ‖Local.components a‖ ≤ 2 * ‖a‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Local.norm_sq_components, mul_pow]
    refine (Finset.sum_le_sum (g := fun _ => ‖a‖ ^ 2) fun i _ => pow_le_pow_left₀ (norm_nonneg _)
      ((a.le_opNorm _).trans_eq (by simp)) 2).trans_eq ?_
    norm_num
  set a := Local.gaugeForm v (formPullback he p (F.localForm k (A n)))
  have h6 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun y => Local.components (a y)) (g := a)
    (ae_of_all (volume.restrict {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < 5 * ρ / 6}) fun y => h5 (a y)) 5
  calc _ ≤ 4 * (ENNReal.ofReal 2 * ENNReal.ofReal (|K| * ρ ^ (3 / 10 : ℝ))) +
          ENNReal.ofReal (C * ρ ^ (3 / 10 : ℝ)) := by
        gcongr
        · refine h6.trans (mul_le_mul_right (hv5.trans (ENNReal.ofReal_le_ofReal ?_)) _)
          gcongr
          exact le_abs_self K
        · refine (hC ρ hρ0 hρR.le).2.trans (ENNReal.ofReal_le_ofReal ?_)
          gcongr 1
          exact Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le (by norm_num)
    _ = _ := by
        rw [← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul zero_le_two,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

omit [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M] in
/-- **The derivative of a section** in an adapted chart. -/
theorem norm_fderiv_read_le {p : EuclideanSpace ℝ (Fin 4) → T.piece k}
    {r : T.piece k → EuclideanSpace ℝ (Fin 4)} {R θ : ℝ}
    (hp : IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R θ) (hθ : θ ≤ 1 / 8)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 R) {f : M → ℍ[ℝ]} (hf : F.IsSmoothAt f (p y)) :
    ContDiffAt ℝ ∞ (fun y => F.read k f (p y)) y ∧ ‖fderiv ℝ (fun y => F.read k f (p y)) y‖ ≤
      4 * (‖F.gradient f (p y)‖ + ‖f (p y)‖ * ∑ i, ‖F.gaugeForm k i (p y)‖) := by
  set z := p y
  have hr : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (F.read k f) z := (MetricBundle.isSmoothAt_iff z.2).1 hf
  have hs : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z : T.piece k => F.read k f z) z :=
    contMDiffAt_subtype_iff.2 hr
  refine ⟨contMDiffAt_iff_contDiffAt.1 (hs.comp y
    (hp.contMDiffOn.contMDiffAt (isOpen_ball.mem_nhds hy))), ?_⟩
  refine (hp.norm_fderiv_comp_le hθ hy (hs.mdifferentiableAt (by simp))).trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  set P : FormSpace := WithLp.toLp 2 fun i => F.gaugeForm k i z (F.read k f z)
  have h1 : toForm (fun i => frameDeriv (T.gaugeFrame k) i fun z : T.piece k => F.read k f z) z =
      F.forms.read k (F.gradient f) z - P := by
    ext i : 1
    refine (T.frameDeriv_gaugeFrame_eq (hr.mdifferentiableAt (by simp)) i).trans ?_
    exact eq_sub_of_add_eq (MetricBundle.forms_read_gradient z.2 hf.isDiffAt i).symm
  have h2 : ‖P‖ ≤ ‖f z‖ * ∑ i, ‖F.gaugeForm k i z‖ := by
    have h3 : ‖P‖ ≤ ∑ i, ‖P i‖ := by
      refine abs_le_of_sq_le_sq' ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _) |>.2
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => norm_nonneg _
    refine h3.trans ((Finset.sum_le_sum fun i _ => (F.gaugeForm k i z).le_opNorm _).trans_eq ?_)
    rw [← Finset.sum_mul, mul_comm, MetricBundle.read, LinearIsometryEquiv.norm_map]
  have h4 : ‖F.forms.read k (F.gradient f) z‖ = ‖F.gradient f z‖ :=
    LinearIsometryEquiv.norm_map _ _
  rw [h1, ← h4]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl h2)

omit [T2Space M] in
/-- **Morrey's lemma on shells**, for sections which vanish at one point. -/
theorem exists_norm_le_shell (F : QuaternionBundle T) {p : EuclideanSpace ℝ (Fin 4) → T.piece k}
    {r : T.piece k → EuclideanSpace ℝ (Fin 4)} {R θ : ℝ}
    (hp : IsFrameChart (T.isLocalFrameOn_gaugeFrame k) p r R θ) (hθ : θ ≤ 1 / 8) :
    ∃ C ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ ≤ R ∧ ∀ ρ ∈ Ioo 0 ρ₀, ∀ (f : M → ℍ[ℝ]) (δ : ℝ), 0 ≤ δ →
      (∀ x ∈ shell p ρ, F.IsSmoothAt f x ∧ ‖f x‖ ≤ 2) → (∃ x ∈ shell p ρ, f x = 0) →
      eLpNorm (F.gradient f) 5 (T.volume.restrict (shell p ρ)) ≤ ENNReal.ofReal δ →
      ∀ x ∈ shell p ρ, ‖f x‖ ≤ C * (ρ ^ (1 / 5 : ℝ) * δ + ρ) := by
  have hR := hp.pos
  obtain ⟨C, hC, hmorrey⟩ := exists_norm_sub_le_shell ℍ[ℝ]
  -- the potential of the bundle
  set Φ : T.piece k → ℝ := fun y => ∑ i, ‖F.gaugeForm k i y‖
  have hΦ : Continuous Φ := continuous_finsetSum _ fun i _ => continuous_iff_continuousAt.2
    fun y => ((F.contMDiffAt_gaugeForm y.2 i).continuousAt.comp
      continuous_subtype_val.continuousAt).norm
  obtain ⟨C₀, hC₀, hΦC⟩ := exists_eLpNorm_image_shell_le hp hΦ
  refine ⟨C * (8 + 16 * C₀), R / 2, half_pos hR, half_le_self hR.le, ?_⟩
  intro ρ hρ f δ hδ hf ⟨x₀, hx₀, hfx₀⟩ hfδ x hx
  have hρ0 : 0 < ρ := hρ.1
  set D : Set (EuclideanSpace ℝ (Fin 4)) := {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < 5 * ρ / 6}
  have hD : IsOpen D := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hDR : D ⊆ ball 0 R := fun y hy => mem_ball_zero_iff.2 (by linarith [hy.2, hρ.2])
  have hpD : IsOpen (p '' D) := hp.isOpen_image_of_subset hD hDR
  have hfs (y) (hy : y ∈ D) : F.IsSmoothAt f (p y) ∧ ‖f (p y)‖ ≤ 2 := hf _ ⟨y, hy, rfl⟩
  set h : EuclideanSpace ℝ (Fin 4) → ℍ[ℝ] := fun y => F.read k f (p y)
  have hh (y) : ‖h y‖ = ‖f (p y)‖ := LinearIsometryEquiv.norm_map _ _
  -- the derivative in coordinates
  set μ := (frameVolume (T.gaugeFrame k)).restrict (p '' D)
  set g : T.piece k → ℝ := fun z => ‖F.gradient f z‖
  have hg : AEStronglyMeasurable g μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ hpD.measurableSet
    rintro _ ⟨y, hy, rfl⟩
    exact ((hfs y hy).1.gradient.continuousAt_norm.comp
      continuous_subtype_val.continuousAt).continuousWithinAt
  have hΦm : AEStronglyMeasurable ((2 : ℝ) • Φ) μ := (hΦ.const_smul 2).aestronglyMeasurable
  have hG : eLpNorm (g + (2 : ℝ) • Φ) 5 μ ≤ ENNReal.ofReal (δ + 2 * (C₀ * ρ ^ (4 / 5 : ℝ))) := by
    rw [ENNReal.ofReal_add hδ (by positivity), ENNReal.ofReal_mul zero_le_two,
      ← Real.enorm_of_nonneg zero_le_two]
    refine (eLpNorm_add_le hg hΦm (by norm_num)).trans (add_le_add ?_
      (eLpNorm_const_smul_le.trans (mul_le_mul_right (hΦC ρ hρ0 hρ.2.le).2 _)))
    rw [eLpNorm_norm, ← eLpNorm_image_piece hpD]
    exact hfδ
  have hpt (y) (hy : y ∈ D) : ‖fderiv ℝ h y‖ ≤ 4 * ‖((g + (2 : ℝ) • Φ) ∘ p) y‖ := by
    refine (norm_fderiv_read_le hp hθ (hDR hy) (hfs y hy).1).2.trans
      (mul_le_mul_of_nonneg_left (le_trans ?_ (Real.le_norm_self _)) (by norm_num))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hfs y hy).2
      (Finset.sum_nonneg fun _ _ => norm_nonneg _))
  have hd5 : eLpNorm (fderiv ℝ h) 5 (volume.restrict D) ≤
      ENNReal.ofReal (8 * δ + 16 * (C₀ * ρ ^ (4 / 5 : ℝ))) := by
    refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fderiv ℝ h) (g := (g + (2 : ℝ) • Φ) ∘ p)
      (ae_restrict_of_forall_mem hD.measurableSet hpt) 5).trans ?_
    refine (mul_le_mul_right ((hp.eLpNorm_comp_le hD.measurableSet hDR (by norm_num)
      (hg.add hΦm)).trans
      (mul_le_mul_right hG _)) _).trans_eq ?_
    rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  obtain ⟨y₀, hy₀, rfl⟩ := hx₀
  obtain ⟨y, hy, rfl⟩ := hx
  have h1 := hmorrey (f := h) hρ0 (by positivity) (fun y h1 h2 =>
    (norm_fderiv_read_le hp hθ (hDR ⟨h1, h2⟩) (hfs y ⟨h1, h2⟩).1).1.of_le (by simp)) hd5
      y hy.1 hy.2 y₀ hy₀.1 hy₀.2
  have h2 : h y₀ = 0 := norm_eq_zero.1 (by rw [hh, hfx₀, norm_zero])
  have h3 : ρ ^ (1 / 5 : ℝ) * ρ ^ (4 / 5 : ℝ) = ρ := by
    rw [← Real.rpow_add hρ0]
    norm_num
  rw [h2, sub_zero, hh] at h1
  refine h1.trans ?_
  have h4 : 0 ≤ C * (ρ ^ (1 / 5 : ℝ) * δ * (16 * C₀) + 8 * ρ) := by positivity
  calc _ = C * (8 * (ρ ^ (1 / 5 : ℝ) * δ) + 16 * C₀ * (ρ ^ (1 / 5 : ℝ) * ρ ^ (4 / 5 : ℝ))) := by
        ring
    _ ≤ _ := by
        rw [h3]
        linarith

end FurtherProofs.InstantonKnot.QuaternionBundle
