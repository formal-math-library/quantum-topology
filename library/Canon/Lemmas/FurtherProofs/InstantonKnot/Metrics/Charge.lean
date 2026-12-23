/-
Charges and distances of connections for another Riemannian metric.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Close
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Rigidity.PlaneCharge

/-!
# Charges and distances for another metric

The charge of a connection does not depend on the Riemannian metric.  Connections which are close to
each other for one metric are so for another one which is the same off a compact set.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.setIntegral_chargeDensity_stretch`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.charge_stretch`: the charge.
* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.exists_isClose`: the distances.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  (G : T.Stretch) {A : M → FormSpace}

/-- The density of the charge for another metric, multiplied by the quotient of the volumes. -/
private theorem smul_chargeDensity_stretch (hA : F.IsConnection A) :
    (fun x => (ENNReal.ofReal (G.toFun x).det⁻¹).toReal •
      (F.stretch G).chargeDensity (G.components A) x) = F.chargeDensity A := by
  funext x
  rw [F.chargeDensity_stretch G (hA.1.isSmoothAt x),
    ENNReal.toReal_ofReal (inv_pos.2 (G.det_pos x)).le, smul_eq_mul,
    inv_mul_cancel_left₀ (G.det_pos x).ne']

variable [MeasurableSpace M] [BorelSpace M]

omit [FiniteDimensional ℝ E] in
private theorem measurable_det_inv : Measurable fun x => ENNReal.ofReal (G.toFun x).det⁻¹ :=
  G.continuous_det.measurable.inv.ennreal_ofReal

variable [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [SigmaCompactSpace M]

namespace QuaternionBundle

/-- **The charge of a set** does not depend on the metric. -/
theorem setIntegral_chargeDensity_stretch (hA : F.IsConnection A) {s : Set M}
    (hs : MeasurableSet s) :
    ∫ x in s, (F.stretch G).chargeDensity (G.components A) x ∂(T.stretch G).volume =
      ∫ x in s, F.chargeDensity A x ∂T.volume := by
  rw [G.volume_stretch, setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_det_inv G)
    (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs, smul_chargeDensity_stretch G hA]

/-- **The charge** does not depend on the metric. -/
theorem charge_stretch (hA : F.IsConnection A) :
    (F.stretch G).charge (G.components A) = F.charge A := by
  have h := setIntegral_chargeDensity_stretch G hA .univ
  rw [setIntegral_univ, setIntegral_univ] at h
  rw [charge, charge, h]

/-- Whether the charge is finite does not depend on the metric. -/
theorem integrable_chargeDensity_stretch (hA : F.IsConnection A) :
    Integrable ((F.stretch G).chargeDensity (G.components A)) (T.stretch G).volume ↔
      Integrable (F.chargeDensity A) T.volume := by
  rw [G.volume_stretch, integrable_withDensity_iff_integrable_smul' (measurable_det_inv G)
    (.of_forall fun _ => ENNReal.ofReal_lt_top), smul_chargeDensity_stretch G hA]

end QuaternionBundle

/-- **Distances for two metrics** which are the same off a compact set. -/
theorem MetricFrame.Stretch.exists_isClose {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : ∃ c : ℝ≥0, 0 < c ∧ ∀ (A B : M → FormSpace) (δ : ℝ≥0∞),
      (T.stretch G).IsClose ∅ (G.components A) (G.components B) δ → T.IsClose ∅ A B (c * δ) := by
  obtain ⟨C, hC⟩ := G.inv.exists_enorm_components_le ℍ[ℝ] hK fun x hx => by
    show (G.toFun x)⁻¹ = 1
    rw [h x hx, inv_one]
  obtain ⟨v, hv, -, hv'⟩ := G.exists_volume_le hK h
  have h1 (A B : M → FormSpace) (x : M) :
      ‖A x - B x‖ₑ ≤ C * ‖G.components A x - G.components B x‖ₑ := by
    have h2 : G.components (A - B) = G.components A - G.components B := by
      rw [sub_eq_add_neg A, ← neg_one_smul ℝ B, G.components_add, G.components_smul, neg_one_smul,
        sub_eq_add_neg]
    have h3 := hC (G.components (A - B)) x
    rwa [G.components_inv, h2] at h3
  have hv0 : (v : ℝ≥0∞) * C ≤ ↑(v * C + 1) := by
    rw [← ENNReal.coe_mul]
    exact ENNReal.coe_le_coe.2 le_self_add
  refine ⟨v * C + 1, by positivity, fun A B δ hAB => ⟨?_, fun p hp => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨D, hD⟩ := hAB.exists_norm_le
    refine ⟨C * D, fun x => ?_⟩
    have h2 := h1 A B x
    rw [enorm_eq_nnnorm, enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h2
    exact (show ‖A x - B x‖ ≤ C * ‖G.components A x - G.components B x‖ from h2).trans
      (mul_le_mul_of_nonneg_left (hD x) C.coe_nonneg)
  · have hp1 : (1 / p).toReal ≤ 1 := by rcases hp with rfl | rfl <;> norm_num
    have hv1 : (v : ℝ≥0∞) ^ (1 / p).toReal ≤ v :=
      (ENNReal.rpow_le_rpow_of_exponent_le (ENNReal.one_le_coe_iff.2 hv) hp1).trans_eq
        (ENNReal.rpow_one _)
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ (h1 A B)) p).trans ?_
    have h2 := (eLpNorm_le_of_measure_le_smul hv').trans
      (mul_le_mul' hv1 (hAB.eLpNorm_le p hp))
    rw [ENNReal.smul_def, smul_eq_mul]
    refine (mul_le_mul' le_rfl h2).trans (le_trans (le_of_eq ?_) (mul_le_mul' hv0 le_rfl))
    ring
  · refine (h1 A B x).trans ?_
    refine (mul_le_mul' ?_ (hAB.enorm_le x hx))
    refine le_trans ?_ hv0
    exact le_mul_of_one_le_left' (ENNReal.one_le_coe_iff.2 hv)

end FurtherProofs.InstantonKnot
