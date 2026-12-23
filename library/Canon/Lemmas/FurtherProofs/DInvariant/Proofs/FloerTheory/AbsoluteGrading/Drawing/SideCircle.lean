import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Drawing.CutDrawing

/-!
# The circle of a side

Each disc of a drawing belongs to a side of one circle, which is exactly what the extension from
that side draws on its rim.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing.sideCircle`: the circle.
-/

noncomputable section

open Set

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing

open FurtherProofs.DInvariant

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {n : ℕ} {z : S}
  {D : Set S} {a : Fin n → Circle → S} {σ : S → ℂ} {stem : Fin n → ℝ → S} {β : Fin n → ℝ}
  (C : CutDrawing z D a σ stem β)

/-- The circle of a side. -/
def sideCircle (_C : CutDrawing z D a σ stem β) (q : Fin (n * 2)) : Circle → S :=
  a (finProdFinEquiv.symm q).1

/-- The circle of a side lies where its extension is used. -/
theorem sideCircle_mem (q : Fin (n * 2)) (t : Circle) : C.sideCircle q t ∈ C.sideSet q := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB q
  · rw [sideCircle, symm_sideA]; exact (C.range_subset i (mem_range_self t)).1
  · rw [sideCircle, symm_sideB]; exact (C.range_subset i (mem_range_self t)).2

/-- The rim of a side is its circle. -/
theorem side_rim {q : Fin (n * 2)} {x : S} (hx : x ∈ C.sideSet q) :
    ‖C.sideMap q x - C.centre q‖ = C.radius q ↔ x ∈ range (C.sideCircle q) := by
  obtain ⟨i, rfl | rfl⟩ := exists_eq_sideA_or_sideB q
  · rw [sideCircle, symm_sideA]; exact C.sideA_rim i x hx
  · rw [sideCircle, symm_sideB]; exact C.sideB_rim i x hx

/-- The extension of a side is continuous on its circle. -/
theorem continuous_sideMap_circle (ha : ∀ i, Continuous (a i)) (q : Fin (n * 2)) :
    Continuous fun t => C.sideMap q (C.sideCircle q t) :=
  (C.sideMap_smooth q).continuousOn.comp_continuous (ha _) (C.sideCircle_mem q)

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.CutDrawing
