/-
Gauges on shells about a point of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.UnitGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.Average
import Canon.Lemmas.FurtherProofs.Orbifold.LinearChart
import Canon.Lemmas.FurtherProofs.Orbifold.Strata

/-!
# Gauges on shells about a point of an orbifold

On the manifold over an orbifold a connection which is small on a small shell in some gauge is small
in a gauge which the moves change little, if the moves keep some point of the shell: the gauge is
normalised at this point.

## Main results

* `FurtherProofs.Orbifold.exists_fixed_of_not_isClopenOnStrata`: the points which the moves keep.
* `FurtherProofs.Orbifold.IsLinearChart.exists_gauge_shell`: the gauge.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Metric MeasureTheory Filter
open FurtherProofs.InstantonKnot.QuaternionBundle (shell exists_gauge_eq_one exists_norm_le_shell)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- **The moves which keep a point keep other points near it**, if the stratum of the point is not a
single point. -/
theorem exists_fixed_of_not_isClopenOnStrata [T1Space X] {x : X} (hx : ¬IsClopenOnStrata I {x})
    {W : Set (Cover I X)} {s : Finset (Move I X)} (hxW : lift x ∈ W) (hW : IsUniformized W s)
    (hs : ∀ m ∈ s, move m (lift x) = lift x) : ∃ u ∈ W, (∀ m ∈ s, move m u = u) ∧ proj u ≠ x := by
  by_contra! h
  refine hx fun x' => ?_
  by_cases hxx : x' = x
  · subst hxx
    exact ⟨W, s, hxW, hW, hs, fun u hu hus => iff_of_true (h u hu hus) rfl⟩
  · obtain ⟨W', s', h1, h2, h3, h4⟩ := exists_isUniformized_centred (y := (lift x' : Cover I X))
      (O := proj ⁻¹' {x}ᶜ) (continuous_proj.continuousAt (isOpen_compl_singleton.mem_nhds
        (by rwa [proj_lift])))
    exact ⟨W', s', h1, h3, h4, fun u hu _ => iff_of_false (h2 hu) hxx⟩

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] {T : MetricFrame I X 4}
  {k : T.cover.Index} {p : EuclideanSpace ℝ (Fin 4) → T.cover.piece k}
  {r : T.cover.piece k → EuclideanSpace ℝ (Fin 4)} {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}

/-- **Gauges on small shells which the moves change little.** -/
theorem IsLinearChart.exists_gauge_shell (h : IsLinearChart T k p r R θ s L) (hθ : θ ≤ 1 / 8)
    (F : QuaternionBundle T) {e : EuclideanSpace ℝ (Fin 4)} (he1 : ‖e‖ = 1)
    (he : ∀ m ∈ s, L m e = e) :
    ∃ K ρ₀ : ℝ, 0 ≤ K ∧ 0 < ρ₀ ∧ ρ₀ ≤ R ∧ ∀ ρ ∈ Ioo 0 ρ₀, ∀ {A : X → FormSpace}
      {v : Cover I X → ℍ[ℝ]} {δ : ℝ}, F.IsConnection A → 0 ≤ δ →
        (∀ z ∈ shell p ρ, F.onCover.IsSmoothAt v z ∧ ‖v z‖ = 1) →
        eLpNorm (F.onCover.gaugeTransform v (A ∘ proj)) 5 (T.cover.volume.restrict (shell p ρ)) ≤
          ENNReal.ofReal δ →
        ∃ w : Cover I X → ℍ[ℝ], (∀ z ∈ shell p ρ, F.onCover.IsSmoothAt w z ∧ ‖w z‖ = 1) ∧
          eLpNorm (F.onCover.gaugeTransform w (A ∘ proj)) 5
            (T.cover.volume.restrict (shell p ρ)) ≤ ENNReal.ofReal (δ + K * ρ ^ (4 / 5 : ℝ)) ∧
          ∀ m ∈ s, ∀ z ∈ shell p ρ, ‖F.along m w z - w z‖ ≤ K * (ρ ^ (1 / 5 : ℝ) * δ + ρ) := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_gauge_eq_one F.onCover h.toIsFrameChart
  obtain ⟨C₂, ρ₀, hρ₀, hρR, h2⟩ := exists_norm_le_shell F.onCover h.toIsFrameChart hθ
  refine ⟨C₁ + |C₂| * (2 * C₁ + 2), ρ₀, by positivity, hρ₀, hρR, fun ρ hρ A v δ hA hδ hv hvδ => ?_⟩
  have hρ0 : 0 < ρ := hρ.1
  set S : Set (EuclideanSpace ℝ (Fin 4)) := {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < 5 * ρ / 6} with hSdef
  have hSR : S ⊆ ball 0 R := fun y hy => mem_ball_zero_iff.2 (by linarith [hy.2, hρ.2])
  have hSo : IsOpen (shell p ρ) := h.isOpen_image_val
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
    hSR
  -- the point which the moves keep
  have heS : (2 * ρ / 3) • e ∈ S := by
    have h3 : ‖(2 * ρ / 3) • e‖ = 2 * ρ / 3 := by
      rw [norm_smul, he1, mul_one, Real.norm_of_nonneg (by positivity)]
    exact ⟨by linarith, by linarith⟩
  set x₀ : Cover I X := Subtype.val (p ((2 * ρ / 3) • e)) with hx₀
  have hx₀S : x₀ ∈ shell p ρ := ⟨_, heS, rfl⟩
  have hmx₀ {m : Move I X} (hm : m ∈ s) : move m x₀ = x₀ := by
    rw [hx₀, ← h.apply_isometry hm (hSR heS), map_smul, he m hm]
  -- the moves map the shell to itself
  have hms {m : Move I X} (hm : m ∈ s) : shell p ρ ⊆ (move m).source ∧
      MapsTo (move m) (shell p ρ) (shell p ρ) := by
    refine ⟨image_subset_iff.2 fun y hy => h.isUniformized.subset_source hm ⟨y, hSR hy, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨L m y, by simpa using hy, h.apply_isometry hm (hSR hy)⟩
  obtain ⟨w, hw, hwx₀, hwδ⟩ := h1 ρ ⟨hρ0, hρ.2.trans_le hρR⟩ (QuaternionBundle.isConnection_comp_proj_iff.2 hA) hv
    x₀ hx₀S
  have hr5 : (0 : ℝ) ≤ ρ ^ (4 / 5 : ℝ) := by positivity
  have hwδ' : eLpNorm (F.onCover.gaugeTransform w (A ∘ proj)) 5
      (T.cover.volume.restrict (shell p ρ)) ≤ ENNReal.ofReal (δ + C₁ * ρ ^ (4 / 5 : ℝ)) := by
    rw [ENNReal.ofReal_add hδ (by positivity)]
    exact hwδ.trans (add_le_add hvδ le_rfl)
  refine ⟨w, hw, hwδ'.trans (ENNReal.ofReal_le_ofReal ?_), fun m hm z hz => ?_⟩
  · gcongr
    exact le_add_of_nonneg_right (by positivity)
  -- the transition function
  have hal (z) (hz : z ∈ shell p ρ) : F.onCover.IsSmoothAt (F.along m w) z ∧
      ‖F.along m w z‖ = 1 :=
    ⟨F.isSmoothAt_along (hw _ ((hms hm).2 hz)).1 ((hms hm).1 hz),
      (QuaternionBundle.norm_along m z).trans (hw _ ((hms hm).2 hz)).2⟩
  have h0 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
  set f : Cover I X → ℍ[ℝ] := fun y => (w y)⁻¹ * F.along m w y - 1 with hf
  have hf1 {z : Cover I X} (hz : z ∈ shell p ρ) :
      F.onCover.IsSmoothAt (fun y => (w y)⁻¹ * F.along m w y) z :=
    InstantonKnot.QuaternionBundle.isSmoothAt_mul (InstantonKnot.QuaternionBundle.isSmoothAt_inv
      (hw z hz).1 (h0 (hw z hz).2)) (hal z hz).1
  have hg0 {z : Cover I X} (hz : z ∈ shell p ρ) : F.onCover.gradient f z =
      F.onCover.gradient (fun y => (w y)⁻¹ * F.along m w y) z := PiLp.ext fun i => by
    rw [InstantonKnot.MetricBundle.gradient_apply, InstantonKnot.MetricBundle.gradient_apply, hf,
      InstantonKnot.MetricBundle.deriv_sub (hf1 hz).isDiffAt
      (InstantonKnot.QuaternionBundle.isSmooth_one.isSmoothAt z).isDiffAt,
      InstantonKnot.QuaternionBundle.deriv_one, sub_zero]
  have h3 := h2 ρ hρ f (2 * (δ + C₁ * ρ ^ (4 / 5 : ℝ))) (by positivity) (fun z hz => ⟨?_, ?_⟩)
    ⟨x₀, hx₀S, ?_⟩ ?_ z hz
  · have h4 : ‖F.along m w z - w z‖ = ‖f z‖ := by
      rw [hf, ← mul_inv_cancel_left₀ (h0 (hw z hz).2) (F.along m w z - w z), norm_mul, (hw z hz).2,
        one_mul, mul_sub, inv_mul_cancel₀ (h0 (hw z hz).2)]
    rw [h4]
    have h5 : ρ ^ (1 / 5 : ℝ) * ρ ^ (4 / 5 : ℝ) = ρ := by
      rw [← Real.rpow_add hρ0]
      norm_num
    have h6 : 0 ≤ ρ ^ (1 / 5 : ℝ) * δ := by positivity
    calc ‖f z‖ ≤ C₂ * (ρ ^ (1 / 5 : ℝ) * (2 * (δ + C₁ * ρ ^ (4 / 5 : ℝ))) + ρ) := h3
      _ = C₂ * (2 * (ρ ^ (1 / 5 : ℝ) * δ) +
          (2 * C₁ * (ρ ^ (1 / 5 : ℝ) * ρ ^ (4 / 5 : ℝ)) + ρ)) := by ring
      _ ≤ |C₂| * (2 * (ρ ^ (1 / 5 : ℝ) * δ) + (2 * C₁ * ρ + ρ)) := by
        rw [h5]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |C₂| * ((2 * C₁ + 2) * (ρ ^ (1 / 5 : ℝ) * δ + ρ)) :=
        mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁) (by positivity)
  · exact (ContMDiffAt.sub (hf1 hz) (InstantonKnot.QuaternionBundle.isSmooth_one.isSmoothAt z)
      ).congr_of_eventuallyEq (.of_forall fun _ => map_sub _ _ _)
  · refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_mul, norm_inv, (hw z hz).2, (hal z hz).2, norm_one]
    norm_num
  · have h4 : F.along m w x₀ = 1 := by
      rw [MetricBundle.along, hmx₀ hm, hwx₀, LinearIsometryEquiv.symm_apply_eq]
      exact (F.onCover.turn_one _ _).trans (F.onCover.turn_one _ _).symm
    simp [hf, h4, hwx₀]
  · have h4 {g : Cover I X → ℍ[ℝ]} (hg : ∀ z ∈ shell p ρ, F.onCover.IsSmoothAt g z ∧ ‖g z‖ = 1) :
        AEStronglyMeasurable (fun z => ‖F.onCover.gaugeTransform g (A ∘ proj) z‖)
          (T.cover.volume.restrict (shell p ρ)) :=
      ContinuousOn.aestronglyMeasurable (fun z hz =>
        ((QuaternionBundle.isConnection_comp_proj_iff.2 hA).isSmoothAt_gaugeTransform
          (eventually_of_mem (hSo.mem_nhds hz) hg)).1.continuousAt_norm.continuousWithinAt)
        hSo.measurableSet
    rw [two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    refine (eLpNorm_mono_ae_real (g := fun z => ‖F.onCover.gaugeTransform w (A ∘ proj) z‖ +
      ‖F.onCover.gaugeTransform (F.along m w) (A ∘ proj) z‖) ?_).trans
        ((eLpNorm_add_le (h4 hw) (h4 hal) (by norm_num)).trans (add_le_add ?_ ?_))
    · refine ae_restrict_of_forall_mem hSo.measurableSet fun z hz => ?_
      rw [hg0 hz]
      exact InstantonKnot.QuaternionBundle.norm_gradient_transition_le (hw z hz).1 (hw z hz).2
        (hal z hz).1 (hal z hz).2
    · rwa [eLpNorm_norm]
    · rw [eLpNorm_norm]
      exact (QuaternionBundle.eLpNorm_gaugeTransform_along_le hA hSo hSo (hms hm).1 (hms hm).2 hw
        5).trans hwδ'

end FurtherProofs.Orbifold
