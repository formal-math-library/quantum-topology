import Canon.Lemmas.Links3.Proofs.ConfigurationSpace.AnomalyCoefficient
import Canon.Lemmas.Manifold3.KKT.Proofs.Invariance

/-!
# The framing anomaly of the configuration space integrals

The proof of the theorem of Kuperberg and Thurston collects the coefficients of the connected
trivalent graphs in a series and calls a multiple of it the framing anomaly.  Both are multiples of
the official anomaly series, whose coefficients are the integrals over the face of total collapse.

## Main results

* `Published3.Links.FramingAnomaly.isAnomalySeries_iff`: the official series is `-16 π²` times that
  of the proof.
* `Published3.Links.FramingAnomaly.isAnomalySeries_iff_framingAnomaly`: the framing anomaly of the
  proof is four times the official series.
-/

namespace Published3.Links.FramingAnomaly

open Jacobi Manifold3 AnomalyCoefficient

/-- **The anomaly series** of the integrals over the face of total collapse is `-16 π²` times the
series of the proof. -/
theorem isAnomalySeries_iff {A : Space.Completed ℝ} :
    IsAnomalySeries A ↔ A = (-(16 * Real.pi ^ 2)) • KKT.anomalySeries := by
  have key (d : ℕ) {r : Diagram (Fin (2 * d + 1 + 1)) Empty → ℝ}
      (hr : ∀ D : Diagram (Fin (2 * d + 1 + 1)) Empty, D.Connected → D.HasNoLoop →
        IsAnomalyCoefficient D (r D)) : (Diagram.namingCount (d + 1) : ℝ)⁻¹ •
          ∑ᶠ D ∈ {D : Diagram (Fin (2 * d + 1 + 1)) Empty | D.Connected ∧ D.HasNoLoop},
            r D • Space.of ℝ (2 * d + 1 + 1) D =
        GradedCompletion.component (Space.degreePart ℝ) (d + 1)
          ((-(16 * Real.pi ^ 2)) • KKT.anomalySeries) := by
    rw [map_smul, KKT.component_anomalySeries, KKT.gradedPart, smul_comm (-(16 * Real.pi ^ 2)),
      Finset.smul_sum, ← finsum_mem_coe_finset]
    refine congrArg _ (finsum_mem_congr (Set.ext fun D => ?_) fun D hD => ?_)
    · rw [Finset.mem_coe, KKT.mem_connectedGraphs, and_comm]
      rfl
    · obtain ⟨hl, hc⟩ := KKT.mem_connectedGraphs.1 (Finset.mem_coe.1 hD)
      rw [isAnomalyCoefficient_iff_graphCoefficient.1 (hr D hc hl), smul_smul]
      rfl
  constructor
  · rintro ⟨h0, h⟩
    refine GradedCompletion.ext fun n => ?_
    obtain _ | d := n
    · rw [h0, map_smul, KKT.component_zero_anomalySeries, smul_zero]
    · obtain ⟨r, hr, h⟩ := h d
      rw [h, key d hr]
  · rintro rfl
    refine ⟨by rw [map_smul, KKT.component_zero_anomalySeries, smul_zero], fun d => ?_⟩
    have hr : ∀ D : Diagram (Fin (2 * d + 1 + 1)) Empty, D.Connected → D.HasNoLoop →
        IsAnomalyCoefficient D (-(16 * Real.pi ^ 2) * KKT.graphCoefficient D) :=
      fun _ _ _ => isAnomalyCoefficient_iff_graphCoefficient.2 rfl
    exact ⟨_, hr, (key d hr).symm⟩

/-- **The framing anomaly** of the proof is four times the anomaly series. -/
theorem isAnomalySeries_iff_framingAnomaly {A : Space.Completed ℝ} :
    IsAnomalySeries A ↔ (4 : ℝ) • A = KKT.framingAnomaly := by
  rw [isAnomalySeries_iff, KKT.framingAnomaly,
    show -(64 * Real.pi ^ 2) = 4 * -(16 * Real.pi ^ 2) by ring, ← smul_smul]
  exact ⟨fun h => congrArg _ h, fun h => smul_right_injective _ (four_ne_zero (α := ℝ)) h⟩

end Published3.Links.FramingAnomaly
