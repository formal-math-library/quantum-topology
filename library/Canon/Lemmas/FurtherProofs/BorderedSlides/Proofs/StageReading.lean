/-
The diagram of a stage of bigons and squares is read on the map of the stage.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.Reading
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.StageIndex

/-!
# Diagrams of stages read on their maps

The bordered diagram of a based stage whose regions without base points are bigons and squares is
read on the map of the stage: its generators are the tuples of darts, and its rigid domains are the
domains on the map with the weight and the values in the sectors.

## Main results

* `FurtherProofs.BorderedNice.IsBased.isReading`.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer Manifold3 FloerTheory.BorderedPairing
open BorderedFloer BorderedFloer.Gluing FloerTheory.BorderedUniqueness.Nice
open Canon.Floer.Heegaard Canon.Floer.Heegaard.Nice Canon.Floer.Heegaard.CurveSystem

noncomputable section

namespace FurtherProofs.BorderedNice.IsBased

open BorderedSlides (IsReading IsDomain rigid weight)

attribute [local implicit_reducible] cappedFrame CurveFrame.toSquareMap

variable {k : ℕ} {Z : PointedMatchedCircle k} {C : AnalyticBorderedDiagram Z.reverse}
  {H : AnalyticBorderedDiagram Z} {ρ : ℝ}
  {b₀ : Fin H.genus → Circle → Capped C H} {γ : Fin C.genus → Circle → Capped C H} {m : ℕ}
  {w : Fin m → Capped C H} {b : Fin H.genus → Circle → Capped C H}
  (h : IsBased γ w b₀ b ρ)
  (G : (stageSystem γ b (stageBase C H ρ w)).CurveFrame (cappedFrame C H).orientation)
  (hp : IsPolygonal γ w b ρ)
  (hhalf : ∀ x, ¬ G.toSquareMap.marked x → G.toSquareMap.half x ≤ 2)
  {z : Fin (4 * k + 1) → (stageSystem γ b (stageBase C H ρ w)).Dart}
  (hz : ∀ j, IsSectorDart G j (z j))
include hp hhalf hz

/-- The rigid domains are the domains on the map with the values in the sectors and the weight. -/
theorem ncard_rigidDomains (x y : h.isFreeSystem.bordered.Generator)
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {c : ℤ}
    (hc : ∀ f, h.isFreeSystem.bordered.embeddedIndex x y f ρs = 1 ↔
      4 * h.isFreeSystem.bordered.embeddedIndex x y f [] = c) :
    (rigidDomains h.isFreeSystem.bordered x y ρs).ncard =
      (rigid (M := G.toSquareMap) (stageCurves G).free z (fun j => (sectorProfile ρs j : ℤ)) c
        (h.dartsAt x.1) (h.dartsAt y.1)).ncard := by
  have hb := h.bijOn_dartValue G hp x y
  have hiff : ∀ f, ((∀ a ∈ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet,
      f a = 0) ∧ Boundedness.IsPositiveDomain h.isFreeSystem.bordered x y f) →
      (((∀ j, f (h.isFreeSystem.bordered.sectorPoint j) = sectorProfile ρs j) ∧
        h.isFreeSystem.bordered.embeddedIndex x y f ρs = 1) ↔
          (∀ j, h.dartValue G f (z j) = sectorProfile ρs j) ∧
            weight (M := G.toSquareMap) (h.dartsAt x.1) (h.dartsAt y.1) (h.dartValue G f) = c) := by
    intro f hf
    have h4 := h.four_mul_embeddedIndex G hf.2.eq_on_regions hf.2.baseRay hp hhalf x y
    refine and_congr (forall_congr' fun j => ?_) ?_
    · rw [h.dartValue_of_isSectorDart G hf.2.eq_on_regions hf.2.baseRay (hz j)]
    · rw [hc, h4, Int.cast_inj]
  have hsub : rigidDomains h.isFreeSystem.bordered x y ρs ⊆ {f |
      (∀ a ∈ h.isFreeSystem.bordered.alphaSet ∪ h.isFreeSystem.bordered.betaSet, f a = 0) ∧
        Boundedness.IsPositiveDomain h.isFreeSystem.bordered x y f} := fun f hf => ⟨hf.1, hf.2.1⟩
  rw [← (hb.injOn.mono hsub).ncard_image]
  refine congrArg ncard (ext fun v => ⟨?_, fun ⟨hv, hv'⟩ => ?_⟩)
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hb.mapsTo ⟨hf.1, hf.2.1⟩, (hiff f ⟨hf.1, hf.2.1⟩).1 hf.2.2⟩
  · obtain ⟨f, hf, rfl⟩ := hb.surjOn hv
    exact ⟨f, ⟨hf.1, hf.2, (hiff f hf).2 hv'⟩, rfl⟩

/-- **The diagram of a stage of bigons and squares is read on the map of the stage.** -/
theorem isReading : IsReading h.isFreeSystem.bordered (stageCurves G) (h.generatorEquiv G) .inr z
    where
  notMem_free j := notMem_outer_of_isSectorDart G (hz j)
  mem_occupied_iff := h.mem_occupied_iff G
  ncard_nil x y := h.ncard_rigidDomains G hp hhalf hz x y fun f =>
    ⟨fun e => by rw [e]; norm_num, fun e => by push_cast at e; linarith⟩
  ncard_singleton x y c hc := h.ncard_rigidDomains G hp hhalf hz x y fun f => by
    rw [embeddedIndex_singleton x y f hc]
    exact ⟨fun e => by push_cast; linarith, fun e => by push_cast at e; linarith⟩

end FurtherProofs.BorderedNice.IsBased
