/-
Approximate solutions near a connection are close to it at all points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Close
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.FarOut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Inequality
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Nearby

/-!
# Approximate solutions are uniformly close

Let `B` be an approximate solution of the perturbed equation of anti-self-duality at which the
constants of the estimates are at most `K`.  An approximate solution which is close to `B` in `L²`
and in `L⁴` has a transform which is close to `B` at all points of a compact set, if its self-dual
curvature is bounded near this set.  On a manifold with cylindrical ends this is true for the whole
manifold.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.exists_forall_norm_gaugeTransform_sub_le`: compact
  sets.
* `FurtherProofs.InstantonKnot.Perturbation.exists_forall_isClose`: manifolds with cylindrical
  ends.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace IsExhaustion norm_le_sum_norm selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

/-- The norm of the self-dual curvature. -/
private theorem norm_selfDualForm_le {M : Type*} {Φ : Fin 3 → M → ℍ[ℝ]} {x : M} {L : ℝ}
    (h : ∀ i, ‖Φ i x‖ ≤ L) : ‖selfDualForm Φ x‖ ≤ 3 * L := by
  refine (norm_le_sum_norm _).trans ?_
  rw [Fin.sum_univ_succ]
  refine (add_le_add norm_zero.le (Finset.sum_le_sum fun i _ => h i)).trans_eq ?_
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T}

/-- Approximate solutions near an approximate solution `B` have transforms whose difference from `B`
is small and solves an elliptic inequality. -/
private theorem exists_forall_gauge (P : Perturbation F) (hE : finrank ℝ E = 4)
    {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) (K : ℝ≥0)
    {η : ℝ≥0} (hη : 0 < η) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ A B, F.IsConnection A → F.IsConnection B → P.IsSliceBound B K →
      eLpNorm (P.equation A) 2 T.volume ≤ ε → eLpNorm (P.equation B) 2 T.volume ≤ ε →
      (∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (A - B) p T.volume ≤ ε) →
      ∃ v ∈ F.gaugeGroup, ∃ w, F.forms.IsSmooth w ∧ F.gaugeTransform v A = B + w ∧
        (∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm w p T.volume ≤ η) ∧
        ∀ x Λ, (∀ i, ‖F.selfDualCurvature A i x‖ ≤ Λ) →
          ‖∑ i, valueSymbol ℍ[ℝ] i (F.forms.deriv i w x)‖ ≤
            |32 * K + 2 + (3 * Λ + 3 * K)| * (1 + ‖w x‖ + ‖w x‖ ^ 2) := by
  refine ⟨sliceRadius K (η / (K + 1)), sliceRadius_pos K (by positivity),
    fun A B hA hB hK hPA hPB hAB => ?_⟩
  obtain ⟨J, w, hJ, hw, ⟨u, hu, huA⟩, hc⟩ := hK.exists_isGaugeEquivalent hE hχ hτ hB hA
    (η := η / (K + 1)) (by positivity) hPB hPA (hAB 2 (by simp)) (hAB 4 (by simp))
  have hwc := QuaternionBundle.isConnection_toForm hw.isSmooth
  have hη1 : η / (K + 1) ≤ η := div_le_self η.2 (le_add_of_nonneg_left K.2)
  refine ⟨u, hu, _, hwc.1, huA, fun p hp => ?_, fun x Λ hΛ => ?_⟩
  · have h1 : eLpNorm (fun y => toForm (w y)) p T.volume ≤ eLpNorm w p T.volume :=
      eLpNorm_mono fun y => (toForm.norm_map _).le
    refine h1.trans ?_
    obtain rfl | rfl : p = 2 ∨ p = 4 := by simpa using hp
    · calc eLpNorm w 2 T.volume = ‖J.1.fst‖ₑ :=
            (eLpNorm_congr_ae hw.fst_ae_eq.symm).trans (Lp.enorm_def _).symm
        _ ≤ ‖J‖ₑ := enorm_le_iff_norm_le.2 (WithLp.norm_fst_le _ J.1)
        _ ≤ η := by
            rw [enorm_eq_nnnorm]
            exact ENNReal.coe_le_coe.2 (hJ.trans hη1)
    · calc eLpNorm w 4 T.volume
          = eLpNorm (F.imaginaryForms.jetValue J) 4 T.volume := (eLpNorm_congr_ae hw.fst_ae_eq).symm
        _ ≤ K * ‖J‖ₑ := hK.isEmbedded J
        _ ≤ (K * (η / (K + 1)) : ℝ≥0) := by
            rw [ENNReal.coe_mul, enorm_eq_nnnorm]
            gcongr
            exact hJ
        _ ≤ η := ENNReal.coe_le_coe.2 (by
            rw [mul_div_assoc', mul_comm]
            exact (div_le_iff₀ (by positivity)).2 (mul_le_mul_of_nonneg_left le_self_add η.2))
  · refine (QuaternionBundle.norm_sum_valueSymbol_le hB hwc ((F.isCoclosed_iff hB hwc).1 hc x)
      (hK.norm_le x) (norm_sub_le_of_le (norm_selfDualForm_le fun i => ?_)
        (norm_selfDualForm_le fun i => hK.curvature_le i x))).trans
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    rw [← huA, QuaternionBundle.selfDualCurvature_gaugeTransform (hA.1.isDiffAt x)
      (hu.1.isSmoothAt x) (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x)]
    simpa [hu.2 x] using hΛ i

/-- **Approximate solutions near an approximate solution** `B` have transforms which are close to
`B` on a compact set, if their self-dual curvature is bounded near this set. -/
theorem exists_forall_norm_gaugeTransform_sub_le (P : Perturbation F) (hE : finrank ℝ E = 4)
    {χ : ℕ → M → ℝ} (hχ : T.IsSlowCutoff χ) {τ : M → ℝ} (hτ : IsExhaustion T.frame τ) (K : ℝ≥0)
    {O L : Set M} (hO : IsOpen O) (hL : IsCompact L) (hLO : L ⊆ O) (Λ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ A B, F.IsConnection A → F.IsConnection B → P.IsSliceBound B K →
      eLpNorm (P.equation A) 2 T.volume ≤ ε → eLpNorm (P.equation B) 2 T.volume ≤ ε →
      (∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (A - B) p T.volume ≤ ε) →
      (∀ x ∈ O, ∀ i, ‖F.selfDualCurvature A i x‖ ≤ Λ) →
      ∃ v ∈ F.gaugeGroup, ∀ x ∈ L, ‖F.gaugeTransform v A x - B x‖ ≤ δ := by
  obtain ⟨η, hη, hsup⟩ := F.isParallelSymbol_valueSymbol.exists_norm_le_of_eLpNorm_le
    isDiracSymbol_valueSymbol hL hO hLO (B := |32 * K + 2 + (3 * Λ + 3 * K)|) (abs_nonneg _) hδ
  obtain ⟨ε, hε, h⟩ := P.exists_forall_gauge hE hχ hτ K hη
  refine ⟨ε, hε, fun A B hA hB hK hPA hPB hAB hΛ => ?_⟩
  obtain ⟨v, hv, w, hw, hvA, hw4, hwΛ⟩ := h A B hA hB hK hPA hPB hAB
  refine ⟨v, hv, fun x hx => ?_⟩
  rw [hvA, Pi.add_apply, add_sub_cancel_left]
  exact hsup w (fun y _ => hw.isSmoothAt y) (fun y hy => hwΛ y Λ (hΛ y hy))
    ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hw4 4 (by simp))) x hx

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → T.End J} {F' : ∀ k, MetricBundle (Φ k).frame ℍ[ℝ]}

/-- **Approximate solutions near an approximate solution** `B` on a manifold with cylindrical ends
have transforms which are close to `B` at all points, if their self-dual curvature is bounded. -/
theorem exists_forall_isClose (P : Perturbation F) (hE : finrank ℝ E = 4) {χ : ℕ → M → ℝ}
    (hχ : T.IsSlowCutoff χ) (h : IsEndSystem τ Φ)
    (hF : ∀ k, (F' k).cylinder.IsIdentification F.toMetricBundle (Φ k).map) (K : ℝ≥0) (Λ : ℝ)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ ∀ A B, F.IsConnection A → F.IsConnection B → P.IsSliceBound B K →
      eLpNorm (P.equation A) 2 T.volume ≤ ε → eLpNorm (P.equation B) 2 T.volume ≤ ε →
      (∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (A - B) p T.volume ≤ ε) →
      (∀ x i, ‖F.selfDualCurvature A i x‖ ≤ Λ) →
      ∃ v ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform v A) B δ := by
  obtain ⟨η, hη, hηδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hδ
  rw [ENNReal.coe_pos] at hη
  obtain ⟨η', hη', hsup⟩ := h.exists_norm_le_of_eLpNorm_le hF
    (abs_nonneg (32 * K + 2 + (3 * Λ + 3 * K))) (NNReal.coe_pos.2 hη)
  obtain ⟨ε, hε, h⟩ := P.exists_forall_gauge hE hχ h.isExhaustion K (lt_min hη hη')
  refine ⟨ε, hε, fun A B hA hB hK hPA hPB hAB hΛ => ?_⟩
  obtain ⟨v, hv, w, hw, hvA, hw4, hwΛ⟩ := h A B hA hB hK hPA hPB hAB
  have h1 := hsup w hw (fun y => hwΛ y Λ (hΛ y)) ((hw4 4 (by simp)).trans
    (ENNReal.coe_le_coe.2 (min_le_right _ _)))
  refine ⟨v, hv, ⟨η, fun x => ?_⟩, fun p hp => ?_, fun x _ => ?_⟩
  · rw [hvA, Pi.add_apply, add_sub_cancel_left]
    exact h1 x
  · simp only [hvA, Pi.add_apply, add_sub_cancel_left]
    exact (hw4 p hp).trans ((ENNReal.coe_le_coe.2 (min_le_left _ _)).trans hηδ.le)
  · rw [hvA, Pi.add_apply, add_sub_cancel_left]
    exact (enorm_le_coe.2 (h1 x)).trans hηδ.le

end FurtherProofs.InstantonKnot.Perturbation
