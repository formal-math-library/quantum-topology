import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Handles.Proofs.HalfStep
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Handles.Proofs.PieceBand

/-!
# The law of one-handles

The map of a sum with `S¹ × S²` makes a one-handle of the pointed diagrams whose new circles are
the core and the wave of a band, so one of their two crossings raises the degree by one half and
the other lowers it by one half.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.hasOneHandleLaw`: the law of one-handles.
-/

open scoped Manifold ContDiff

open Set Function HeegaardFloer FloerAnalysis

open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

/-- A sum with `S¹ × S²` is a one-handle of the pointed diagrams. -/
theorem exists_isPointedHandle {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} {D : AnalyticDiagram o} {D' : AnalyticDiagram o'}
    {f : OpenPartialHomeomorph D.Surface D'.Surface} {a b : Fin (D'.genus + 1 - 1)}
    (hsum : IsOneHandleSum D D' f a b) (hd : 0 < D.genus + 1 - 1) (hd' : 0 < D'.genus + 1 - 1) :
    ∃ P K, IsPointedHandle (pointed D hd) (pointed D' hd') f P K a b := by
  obtain ⟨p, q, K, h⟩ := exists_isHandlePiece hsum
  obtain ⟨hgen, -, -, -, -, -, -, -, -, hl, hu⟩ := hsum
  refine ⟨{p, q}, K, rfl, rfl, ?_, h.isCarrier, ?_, fun _ => h.basepoint_notMem, ?_,
    h.lower_subset, h.upper_subset, hl, hu⟩
  · show D'.genus + 1 - 1 = D.genus + 1 - 1 + 1
    omega
  · rintro x (rfl | rfl) m
    exacts [h.fst_mem, h.snd_mem]
  · show f '' range (fun _ : Fin 1 => D.basepoint) = range fun _ : Fin 1 => D'.basepoint
    rw [range_const, range_const, image_singleton, h.map_basepoint]

/-- **The law of one-handles.**  A degree kept by the moves that has the law of two-handles has
the law of one-handles. -/
theorem hasOneHandleLaw {δ : PointedDegree} (hδ : IsMoveDegree δ) (htwo : HasTwoHandleLaw δ) :
    HasOneHandleLaw δ := by
  intro Y _ _ _ _ _ Y' _ _ _ _ _ o o' D D' hd hd' f a b x x₁ x₂ θ₁ θ₂ hsum hxt h₁t h₂t hne hθ
    hx₁ hx₂
  obtain ⟨P, K, h⟩ := exists_isPointedHandle hsum hd hd'
  obtain ⟨G, hG⟩ := exists_isTranslateBand hsum hd'
  obtain ⟨θ, hθm, hup⟩ := h.exists_degree_eq_add_half hδ htwo hG x hxt
  obtain ⟨θ', hθm', hdown⟩ := h.exists_degree_eq_sub_half hδ htwo hG x hxt
  rw [← hθ] at hθm hθm'
  simp only [mem_insert_iff, mem_singleton_iff] at hθm hθm'
  rcases hθm with rfl | rfl <;> rcases hθm' with rfl | rfl
  · linarith [hup x₁ hx₁ h₁t, hdown x₁ hx₁ h₁t]
  · rw [hup x₁ hx₁ h₁t, hdown x₂ hx₂ h₂t]
    rfl
  · rw [hup x₂ hx₂ h₂t, hdown x₁ hx₁ h₁t, pair_comm]
    rfl
  · linarith [hup x₂ hx₂ h₂t, hdown x₂ hx₂ h₂t]

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

end
