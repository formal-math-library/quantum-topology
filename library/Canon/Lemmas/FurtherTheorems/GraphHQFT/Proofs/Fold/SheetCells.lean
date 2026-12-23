/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ToFilling
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Reverse
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.Corner
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Neighbours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.ClosedGraph

/-!
# The triangles of the pages of an upright graph and those of its strips

The edge of a thickened upright graph has triangles on the pages of its coupons and others on the
sheets along its strips.  There is a triangle of a strip for every triangle of a page.  The corners
in front of a coupon and behind it are the same.  The left end of the slit of an arc becomes the
point in front of its middle, the right end the one behind it.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.cutGraph`: the graph with its pages.
* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.stripFace`: the triangles of the strips.
* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.stripCorner`: their corners.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.stripFace_vertex`
-/

open Set RibbonGraphB
open FurtherTheorems.GraphHQFT (CutGraph backwards)
open FieldTheoryResults.SurgeryHQFT (box)
open FieldTheoryResults.CutExterior (cellCorner)

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The diagonals of the sheets: on the left of an arc they rise, on its right they fall, looking
from its start in front. -/
def rises (a : Γ.Flank) : Bool :=
  a.2 != a.1.2

/-- The corners of the triangles of a strip. -/
theorem sheetFace_vertex (l : Γ.Leg) (o ρ near : Bool) (i : Fin 3) :
    sheetFace (l.tip, o) ρ near (stdSimplex.vertex i) = bif (cornerBit ρ near i).1 then
      Γ.coupon l.1 (1 / 2, 1 / 2, outward (cornerBit ρ near i).2) else
      Γ.arc l.tip.1 (1 / 2, 1 / 2, outward (cornerBit ρ near i).2) := by
  refine (congrArg (sheet _) (vertex_sum_corner ρ near i)).trans ((sheet_outward _ _ _).trans ?_)
  rcases (cornerBit ρ near i).1 with _ | _
  · refine (block_zero_arm l o (s := 0) (by norm_num) _).trans ?_
    simp
  · obtain ⟨q, rfl, e⟩ := block_zero_seat l o (s := 1) (by norm_num) le_rfl
      (outward_mem (cornerBit ρ near i).2)
    refine e.trans ?_
    simp

namespace IsUpright

variable (h : Γ.IsUpright)

/-- An upright graph as a graph without cut arcs, with its arcs named by the inputs. -/
abbrev cutGraph : CutGraph W :=
  .ofUncut h.byInputs

/-- The place of an arc on the bottom (`false`) or the top of a coupon. -/
def leg (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.legs c false).length) : Γ.Leg :=
  ⟨c, b, j.cast (by cases b; exacts [rfl, (h.2 c).1.symm])⟩

/-- The flank and the part of the triangle of a strip for a triangle of a page. -/
def stripCell (y : h.cutGraph.Cell) : Γ.Flank × Bool :=
  (((h.leg y.1 y.2.1 y.2.2.1).tip, ![y.2.1, y.2.1, !y.2.1, !y.2.1] y.2.2.2),
    ![true, false, false, true] y.2.2.2)

/-- **The triangle of a strip** for a triangle of a page, with its corners in the same order. -/
def stripFace (y : h.cutGraph.Cell) : C(stdSimplex ℝ (Fin 3), W.W) :=
  backwards (sheetFace (h.stripCell y).1 (rises (h.stripCell y).1) (h.stripCell y).2)

/-- The corners of the triangles of the strips. -/
def stripCorner : h.cutGraph.Corner → W.W :=
  Sum.elim (fun p => h.cutGraph.corner (.inl p)) fun p =>
    h.cutGraph.thick p.1 (1 / 2, 1 / 2, -outward p.2)

theorem tip_leg_snd (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.legs c false).length) :
    (h.leg c b j).tip.2 = !b :=
  h.end_eq (List.get_mem (Γ.legs c b) _)

theorem rises_leg (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.legs c false).length) (o : Bool) :
    rises ((h.leg c b j).tip, o) = (o == b) := by
  rw [rises, h.tip_leg_snd]
  cases o <;> cases b <;> rfl

/-- The arc at a slot of a page is the one at the place on the coupon. -/
theorem arc_sideArc (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.legs c false).length) (e : Bool) :
    h.cutGraph.arc (h.cutGraph.sideArc c b j) e = Γ.arc (h.leg c b j).tip.1 := by
  cases b
  · rfl
  · exact congrArg Γ.arc (h.legEquiv_false_perm_symm c (j.cast (h.2 c).1.symm))

theorem thick_strand_sideArc (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.legs c false).length) :
    h.cutGraph.thick (h.cutGraph.strand (h.cutGraph.sideArc c b j) b) =
      Γ.arc (h.leg c b j).tip.1 :=
  (h.cutGraph.thick_strand _ b).trans (h.arc_sideArc c b j b)

/-- **The corners of the triangles of the strips** are those of the pages, moved. -/
theorem stripFace_vertex (y : h.cutGraph.Cell) (l : Fin 3) :
    h.stripFace y (stdSimplex.vertex l) = h.stripCorner (h.cutGraph.cellVertex y l) := by
  have hr : stdSimplex.map Fin.rev (stdSimplex.vertex (S := ℝ) l) = stdSimplex.vertex l.rev :=
    stdSimplex.map_vertex _ _
  rw [stripFace, FurtherTheorems.GraphHQFT.backwards_apply, hr]
  obtain ⟨c, b, j, m⟩ := y
  have hρ := h.rises_leg c b j
  have ht := h.thick_strand_sideArc c b j
  have hl : ∀ v : Bool × Bool, (bif v.1 then Γ.coupon c (1 / 2, 1 / 2, outward v.2) else
      Γ.arc (h.leg c b j).tip.1 (1 / 2, 1 / 2, outward v.2)) = h.stripCorner (bif v.1 then
        .inl (c, !v.2) else .inr (h.cutGraph.strand (h.cutGraph.sideArc c b j) b, !v.2)) := by
    rintro ⟨v₁, v₂⟩
    cases v₁
    · refine Eq.trans ?_ (congrFun ht _).symm
      cases v₂ <;> norm_num [outward]
    · refine congrArg (Γ.coupon c) ?_
      cases v₂ <;> simp [outward, FieldTheoryResults.CutExterior.poleBox]
  refine (sheetFace_vertex (h.leg c b j) _ _ _ _).trans ((hl _).trans (congrArg _ ?_))
  fin_cases m <;> simp only [stripCell, hρ] <;> fin_cases l <;> cases b <;> rfl

end IsUpright

end FurtherTheory.GraphHQFT.RibbonGraph

end
