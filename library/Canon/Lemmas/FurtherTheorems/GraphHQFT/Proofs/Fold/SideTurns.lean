/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SheetCells
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimPattern

/-!
# Sides of triangles of pages and of strips

The corners of the triangles of the pages are moved to those of the triangles of the strips: the
ends of the slit of an arc along quarters of the ring about its middle.  Up to homotopy on the edge
of the thickened graph, the sides of the triangles of the pages are moved along to those of the
strips.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.turn`: the ways of the corners.
* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.IsTurned`: sides of both kinds in a simply
  connected part of the edge of the thickened graph.
-/

open Set RibbonGraphB
open FurtherTheorems.GraphHQFT (CutGraph)
open DefectTQFT.TetraSystem (edgeCurve)
open FieldTheoryResults.CutOpen (edge)
open scoped unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- A weight of a point of the side between the other two corners. -/
theorem edgeCurve_zero_two (t : I) : edgeCurve (0 : Fin 3) 2 t 1 = 0 := by
  refine (FieldTheoryResults.Orbifold.map_coord _ _ _).trans ?_
  simp

end FurtherTheorems.GraphHQFT

namespace FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)

theorem body_cutGraph : h.cutGraph.body = Γ.body := by
  ext w
  rw [mem_body_iff]
  simp only [CutGraph.body, mem_union, mem_iUnion]
  refine or_congr_right ⟨fun ⟨a, _, h'⟩ => ⟨_, h'⟩, fun ⟨r, h'⟩ => ?_⟩
  obtain ⟨a, rfl⟩ := (h.legEquiv false).surjective r
  exact ⟨a, false, h'⟩

theorem exterior_cutGraph : h.cutGraph.exterior = Γ.exterior := by
  rw [CutGraph.exterior, body_cutGraph]
  rfl

/-- The sides of the strips in the gaps. -/
theorem exists_stripFace_eq (t : I) : ∃ ζ ∈ Icc (-1 : ℝ) 1, ∀ c b j,
    h.stripFace ⟨c, b, j, 0⟩ (edgeCurve 0 2 t) = block ((h.leg c b j).tip, b) (1, edge ζ) ∧
      h.stripFace ⟨c, b, j, 3⟩ (edgeCurve 0 2 t) =
        block ((h.leg c b j).tip, !b) (1, edge ζ) := by
  set q := stdSimplex.map Fin.rev (edgeCurve (0 : Fin 3) 2 t)
  have hq : q 1 = 0 := (FurtherTheorems.GraphHQFT.map_rev_apply _ _).trans
    (FurtherTheorems.GraphHQFT.edgeCurve_zero_two t)
  have hs := stdSimplex.sum_eq_one q
  rw [Fin.sum_univ_three, hq, add_zero] at hs
  have e : ∀ ρ, ∑ i, q i • corner ρ true i = (1, (∑ i, q i • corner false true i).2) := by
    intro ρ
    cases ρ <;> simp [Fin.sum_univ_three, hq, corner, cornerBit, level, hs]
  refine ⟨_, (((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => q.2.1 i)
    q.2.2 fun i _ => corner_mem false true i).2, fun c b j => ⟨?_, ?_⟩⟩ <;>
  exact congrArg (sheet _) (e _)

/-- A quarter of the ring about the middle of an arc: from its left side to the front, or from its
right side to the back. -/
def quarter (right : Bool) (t : ℝ) : ℝ × ℝ × ℝ :=
  bif right then (1 - max 0 (t - 1 / 2), 1 / 2, -min 1 (200 / 9999 + 2 * t)) else
    (max 0 (t - 1 / 2), 1 / 2, min 1 (200 / 9999 + 2 * t))

/-- The way of a corner. -/
def turn (v : h.cutGraph.Corner) (t : I) : W.W :=
  Sum.elim (fun p => h.cutGraph.corner (.inl p))
    (fun p => h.cutGraph.thick p.1 (quarter p.2 t)) v

/-- A side of the triangle of a page, that of the triangle of the strip and the ways of the corners
are in one simply connected part of the edge of the thickened graph. -/
def IsTurned (y : h.cutGraph.Cell) (l l' : Fin 3) : Prop :=
  ∃ D ⊆ Γ.body ∩ Γ.exterior, IsSimplyConnected D ∧
    (∀ s, h.cutGraph.cellFace y (edgeCurve l l' s) ∈ D ∧ h.stripFace y (edgeCurve l l' s) ∈ D) ∧
      ∀ t, h.turn (h.cutGraph.cellVertex y l) t ∈ D ∧ h.turn (h.cutGraph.cellVertex y l') t ∈ D

theorem turn_zero (v : h.cutGraph.Corner) : h.turn v 0 = h.cutGraph.corner v := by
  rcases v with p | ⟨r, right⟩
  · rfl
  · have hl : h.cutGraph.slitLevel r = 1 / 2 := if_neg (notMem_empty r.1.1)
    refine congrArg (h.cutGraph.thick r) ?_
    rw [CutGraph.endPlace, hl]
    cases right <;> norm_num [quarter, FieldTheoryResults.CutExterior.endBox]

theorem turn_one (v : h.cutGraph.Corner) : h.turn v 1 = h.stripCorner v := by
  rcases v with p | ⟨r, right⟩
  · rfl
  · refine congrArg (h.cutGraph.thick r) ?_
    cases right <;> norm_num [quarter, outward]

end FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

end
