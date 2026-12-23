/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap

/-!
# Points of the sheets

The sheets on the sides of the strips are where a thickened graph meets its exterior.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.exists_sheet_eq`
-/

open Set RibbonGraphB FieldTheoryResults.CutOpen

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- Inner points of a strip stay inside. -/
theorem StripMap.map_mem_inner (A : Γ.StripMap) (h) {p : ℝ × ℝ}
    (hp : p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) :
    A.map h p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  have hi : interior stripBox = Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
    rw [stripBox, interior_prod_eq, interior_Icc, interior_Icc]
  rw [← hi] at hp ⊢
  exact mapsTo_interior (A.continuousOn h) (A.bijOn h) hp

/-- The points of the sheets: where the thickened graph meets its exterior. -/
theorem exists_sheet_eq (hΓ : ∀ c, ∃ top, Γ.legs c top ≠ []) {w : W.W} (hw : w ∈ Γ.exterior) (hw' : w ∈ Γ.body) :
    ∃ a : Γ.Flank, ∃ p ∈ stripBox, sheet a p = w := by
  rw [← iUnion_block hΓ] at hw'
  obtain ⟨a, p, hp, rfl⟩ := mem_iUnion.1 hw'
  have h : ¬ block a p ∈ interior Γ.body := hw
  rw [block_mem_interior_iff hp, not_and_or, not_lt, not_lt] at h
  obtain ⟨ζ, hζ, h⟩ := exists_edge_eq hp.2 (h.imp (fun h => le_antisymm hp.2.1.2 h) fun h =>
    le_antisymm (abs_le.2 hp.2.2) h)
  exact ⟨a, (p.1, ζ), ⟨hp.1, hζ⟩, congrArg (fun u => block a (p.1, u)) h⟩

theorem sheet_mem_box {p : ℝ × ℝ} (hp : p ∈ stripBox) :
    (p.1, edge p.2) ∈ FieldTheoryResults.SurgeryHQFT.box :=
  ⟨hp.1, edge_mem hp.2⟩

theorem edge_fst_pos {ζ : ℝ} (hζ : ζ ∈ Ioo (-1 : ℝ) 1) : 0 < (edge ζ).1 :=
  lt_min one_pos (by linarith [abs_lt.2 hζ])

end FurtherTheory.GraphHQFT.RibbonGraph
