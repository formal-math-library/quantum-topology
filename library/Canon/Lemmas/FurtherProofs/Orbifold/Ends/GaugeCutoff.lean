/-
Gauge transformations over orbifolds which tend to the identity are cut off.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.MeanGaugeLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.NearIdentity

/-!
# Cutting off gauge transformations over orbifolds

Let a gauge transformation be defined far out, tend to the identity there and carry a connection to
one which is near it.  Far out it agrees with gauge transformations of the whole orbifold which are
as close to the identity as desired.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_gauge_eq_one`: the cut-off gauge
  transformation.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_boundedGaugeGroup_eq`: it is close to the
  identity, with its derivatives.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace stepCutoff contDiff_stepCutoff stepCutoff_eq_one
  stepCutoff_eq_zero stepCutoff_nonneg stepCutoff_le_one exists_bound_deriv_stepCutoff)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {τ : M → ℝ}

/-- **A gauge transformation which is close to the identity far out** is cut off: it is replaced by
the identity before the time `c`. -/
theorem exists_gauge_eq_one (F : QuaternionBundle T) (hτ : T.IsExhaustion τ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]), F.IsConnection A →
      ∀ (q : M → ℍ[ℝ]) (c δ : ℝ), 0 ≤ δ → δ ≤ 1 / 2 →
        (∀ x, c ≤ τ x → F.IsSmoothAt q x ∧ ‖q x‖ = 1 ∧ ‖q x - 1‖ ≤ δ) →
          ∃ w ∈ F.gaugeGroup, (∀ x, c + 1 ≤ τ x → w x = q x) ∧ ∀ x, ‖w x - 1‖ ≤ 2 * δ ∧
            ‖F.defect A A w x‖ ≤ D * δ +
              {x | c ≤ τ x}.indicator (fun x => 2 * ‖F.gaugeTransform q A x - A x‖) x := by
  obtain ⟨D, hD0, hD⟩ := exists_bound_deriv_stepCutoff
  obtain ⟨B, hB⟩ := hτ.exists_bound
  refine ⟨2 * (√n * (D * |B|)), by positivity, fun A hA q c δ hδ0 hδ hq => ?_⟩
  set χ : M → ℝ := fun x => stepCutoff c (τ x)
  have hχ : IsSmoothFunction I χ := (contDiff_stepCutoff c).contMDiff.comp hτ.contMDiff
  set p : M → ℍ[ℝ] := fun x => q x + χ x • (1 - q x)
  have hp1 {x : M} (hx : τ x < c) : p =ᶠ[𝓝 x] fun _ => 1 := by
    filter_upwards [(isOpen_lt hτ.contMDiff.continuous continuous_const).mem_nhds hx] with y hy
    show q y + stepCutoff c (τ y) • (1 - q y) = 1
    rw [stepCutoff_eq_one (le_of_lt hy), one_smul, add_sub_cancel]
  have hpδ (x : M) : ‖p x - 1‖ ≤ δ := by
    rcases lt_or_ge (τ x) c with hx | hx
    · rw [(hp1 hx).eq_of_nhds, sub_self, norm_zero]
      exact hδ0
    · rw [show p x - 1 = (1 - χ x) • (q x - 1) by simp only [p]; module, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 (stepCutoff_le_one _ _))]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (stepCutoff_nonneg _ _))).trans
        (hq x hx).2.2
  have hp2 (x : M) : 1 / 2 ≤ ‖p x‖ := by
    have h1 := norm_sub_norm_le (1 : ℍ[ℝ]) (p x)
    rw [norm_one, norm_sub_rev] at h1
    linarith [hpδ x]
  have hp0 (x : M) : p x ≠ 0 := norm_pos_iff.1 (one_half_pos.trans_le (hp2 x))
  have hq' {x : M} (hx : c ≤ τ x) : F.IsSmoothAt (fun x => 1 - q x) x := by
    simpa only [neg_smul, one_smul, ← sub_eq_add_neg] using
      (isSmooth_one.isSmoothAt x).add ((hq x hx).1.smul
        ((isSmoothFunction_const (-1 : ℝ)).isSmoothFunctionAt x))
  have hps (x : M) : F.IsSmoothAt p x := by
    rcases lt_or_ge (τ x) c with hx | hx
    · exact (isSmooth_one.isSmoothAt x).congr_of_eventuallyEq (hp1 hx)
    · exact (hq x hx).1.add ((hq' hx).smul (hχ.isSmoothFunctionAt x))
  refine ⟨fun x => ‖p x‖⁻¹ • p x, ⟨MetricBundle.isSmooth_iff.2 fun x =>
    (isSmoothAt_inv_norm_smul (hps x) (hp0 x)).2, fun x => ?_⟩, fun x hx => ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hp0 x))]
  · have h1 : p x = q x := by
      show q x + stepCutoff c (τ x) • _ = q x
      rw [stepCutoff_eq_zero hx, zero_smul, add_zero]
    show ‖p x‖⁻¹ • p x = q x
    rw [h1, (hq x (by linarith)).2.1, inv_one, one_smul]
  · have h1 : ‖‖p x‖⁻¹ • p x - p x‖ ≤ δ := by
      have h2 : ‖p x‖⁻¹ • p x - p x = (1 - ‖p x‖) • ‖p x‖⁻¹ • p x := by
        rw [sub_smul, one_smul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (hp0 x)), one_smul]
      rw [h2, norm_smul, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hp0 x)), mul_one, Real.norm_eq_abs,
        ← norm_one (α := ℍ[ℝ])]
      exact (abs_norm_sub_norm_le _ _).trans ((norm_sub_rev _ _).trans_le (hpδ x))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (p x) _).trans ?_
    linarith [hpδ x]
  · refine (norm_defect_inv_norm_smul_le (hps x) (hp0 x) (hA.2 x) (hA.2 x)).trans ?_
    have hone : F.defect A A (fun _ => 1) x = 0 := PiLp.ext fun i => by
      simp [defect_apply, deriv_one]
    rcases lt_or_ge (τ x) c with hx | hx
    · have h1 : F.defect A A p x = F.defect A A (fun _ => 1) x := PiLp.ext fun i => by
        rw [defect_apply, defect_apply, MetricBundle.deriv_congr_of_eventuallyEq (hp1 hx),
          (hp1 hx).eq_of_nhds]
      rw [h1, hone, norm_zero, mul_zero]
      exact add_nonneg (by positivity) (indicator_nonneg (fun _ _ => by positivity) x)
    · obtain ⟨hqs, hq1, hqδ⟩ := hq x hx
      have h2 : F.defect A A (fun x => 1 - q x) x = -F.defect A A q x := PiLp.ext fun i => by
        rw [defect_apply, PiLp.neg_apply, defect_apply,
          MetricBundle.deriv_sub (isSmooth_one.isDiffAt x) hqs.isDiffAt, deriv_one]
        noncomm_ring
      have h3 : F.defect A A p x = F.defect A A q x + F.defect A A (fun x => χ x • (1 - q x)) x :=
        defect_add hqs.isDiffAt ((hq' hx).smul (hχ.isSmoothFunctionAt x)).isDiffAt
      have h4 := defect_smul (A := A) (B := A) (hχ.isDiffFunctionAt x)
        (hq' hx).isDiffAt
      have h5 : ‖T.tensorDeriv ℍ[ℝ] χ x (1 - q x)‖ ≤ √n * (D * |B|) * δ := by
        refine (ContinuousLinearMap.le_of_opNorm_le _ (T.norm_tensorDeriv_le (C := D * |B|)
          (by positivity) fun i => ?_) _).trans ?_
        · rw [hτ.frameDeriv_comp ((contDiff_stepCutoff c).differentiable (by simp)), abs_mul]
          exact mul_le_mul (hD _ _) ((hB x i).trans (le_abs_self B)) (abs_nonneg _) hD0
        · rw [norm_sub_rev]
          exact mul_le_mul_of_nonneg_left hqδ (by positivity)
      have h6 : ‖F.defect A A p x‖ ≤ ‖F.defect A A q x‖ + √n * (D * |B|) * δ := by
        rw [h3, h4, h2, show F.defect A A q x + (χ x • -F.defect A A q x +
          T.tensorDeriv ℍ[ℝ] χ x (1 - q x)) = (1 - χ x) • F.defect A A q x +
            T.tensorDeriv ℍ[ℝ] χ x (1 - q x) by module]
        refine (norm_add_le _ _).trans (add_le_add ?_ h5)
        rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (stepCutoff_le_one _ _))]
        exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (stepCutoff_nonneg _ _))
      rw [indicator_of_mem (show x ∈ {x | c ≤ τ x} from hx), norm_gaugeTransform_sub hq1]
      refine (mul_le_mul ((inv_le_comm₀ (one_half_pos.trans_le (hp2 x)) two_pos).2
        ((by norm_num : (2 : ℝ)⁻¹ = 1 / 2).trans_le (hp2 x))) h6 (norm_nonneg _)
          two_pos.le).trans_eq ?_
      ring

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {Φ : κ → T.End J}

/-- **Gauge transformations near the identity** with given values far out. -/
theorem exists_boundedGaugeGroup_eq (hτ : IsEndSystem τ Φ) {A A' : M → FormSpace}
    (hA : F.IsConnection A) {a : ℝ≥0} (ha : ∀ x, ‖A x‖ ≤ a) (hA' : T.IsNear A' A) {q : M → ℍ[ℝ]}
    {R : ℝ} (hq : ∀ x, R < τ x → F.IsSmoothAt q x ∧ ‖q x‖ = 1 ∧ F.gaugeTransform q A x = A' x)
    (hq1 : ∀ δ > 0, ∃ c, ∀ x, c < τ x → ‖q x - 1‖ ≤ δ) {η : ℝ≥0} (hη : 0 < η) :
    ∃ w : F.boundedGaugeGroup, F.IsNearOne η w.1.1 ∧ ∃ c, ∀ x, c < τ x → w.1.1 x = q x := by
  obtain ⟨D, hD0, hDw⟩ := exists_gauge_eq_one F hτ.isExhaustion
  lift D to ℝ≥0 using hD0
  obtain ⟨δ, hδ0, hδ⟩ := exists_pos_mul_lt (lt_min (NNReal.coe_pos.2 hη) one_pos) (2 + (D + 4 * a))
  obtain ⟨hδη, hδ1⟩ := lt_min_iff.1 hδ
  have hDδ : 0 ≤ (D + 4 * a) * δ := by positivity
  rw [add_mul] at hδη hδ1
  obtain ⟨c₁, hc₁0, hc₁⟩ := hτ.exists_eLpNorm_four_le hA'.memLp_four (half_pos hη)
  obtain ⟨c₂, hc₂⟩ := hq1 δ hδ0
  obtain ⟨K, hK⟩ := hA'.exists_norm_le
  obtain ⟨c, hc⟩ : ∃ c, ∀ x, c ≤ τ x → (c₁ < τ x ∧ c₂ < τ x) ∧ R < τ x :=
    ⟨max (max c₁ c₂) R + 1, fun x hx => by
      simpa only [max_lt_iff] using (lt_add_one _).trans_le hx⟩
  obtain ⟨w, hw, hwq, hw1⟩ := hDw A hA q c δ hδ0.le (by linarith) fun x hx =>
    ⟨(hq x (hc x hx).2).1, (hq x (hc x hx).2).2.1, hc₂ x (hc x hx).1.2⟩
  have hm : MeasurableSet {x | c ≤ τ x} :=
    measurableSet_le measurable_const hτ.contMDiff.continuous.measurable
  have hgr (x : M) :
      ‖F.gradient w x‖ ≤ η + {x | c ≤ τ x}.indicator (fun x => 2 * ‖A' x - A x‖) x := by
    have h1 : {x | c ≤ τ x}.indicator (fun x => 2 * ‖F.gaugeTransform q A x - A x‖) =
        {x | c ≤ τ x}.indicator fun x => 2 * ‖A' x - A x‖ :=
      indicator_congr fun x hx => by rw [(hq x (hc x hx).2).2.2]
    have h2 : ‖w x - 1‖ * ‖A x‖ ≤ 2 * δ * a :=
      mul_le_mul (hw1 x).1 (ha x) (norm_nonneg _) (by positivity)
    have h3 := (norm_gradient_le A x).trans (add_le_add_left (hw1 x).2 _)
    rw [h1] at h3
    linarith
  refine ⟨⟨⟨w, hw⟩, η + (2 * K).toNNReal, fun x i => ?_⟩, ⟨fun x => (hw1 x).1.trans (by linarith),
    _, ?_, ?_, hgr⟩, _, fun x hx => hwq x hx.le⟩
  · refine (PiLp.norm_apply_le (F.gradient w x) i).trans ((hgr x).trans ?_)
    refine add_le_add le_rfl ((indicator_le_self' (fun _ _ => by positivity) x).trans ?_)
    exact (mul_le_mul_of_nonneg_left (hK x) two_pos.le).trans (Real.le_coe_toNNReal _)
  · exact (hA'.memLp_two.1.norm.const_mul 2).indicator hm
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hm]
    refine (eLpNorm_const_smul (2 : ℝ) (fun x => ‖A' x - A x‖) 4 _).trans_le ?_
    rw [eLpNorm_norm]
    refine (mul_le_mul_right ((eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx =>
      (hc x hx).1.1) le_rfl)).trans hc₁) _).trans_eq ?_
    rw [Real.enorm_of_nonneg two_pos.le, ENNReal.ofReal_ofNat, ENNReal.coe_div two_ne_zero,
      ENNReal.coe_ofNat, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]

end FurtherProofs.Orbifold.QuaternionBundle
