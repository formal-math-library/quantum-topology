/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.Faces
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Exterior.BodyChart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.SheetMap

/-!
# The sheets of a cut graph

Each coupon of a cut graph has two sheets, the copies of its rectangle less the holes towards the
inputs and towards the outputs.  They go over the surface of the box of the coupon and, about each
hole, over the tube round the half of the arc there.  Triangles cut them.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.sheet`: the sheets.
* `FurtherTheorems.GraphHQFT.CutGraph.Cell`, `cellFace`: the triangles on the sheets.
* `FurtherTheorems.GraphHQFT.CutGraph.cellSide`, `cellMiddle`: the middles of their sides and their
  barycentres.
* `FurtherTheorems.GraphHQFT.CutGraph.slitSide`: the middles of the halves of the slits of arcs.
-/

open Set
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open FieldTheoryResults.CutExterior (couponPage stdFace cellTriangle)
open DefectTQFT.TetraSystem (edgeMiddle)

noncomputable section

namespace FurtherTheorems.GraphHQFT.CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W)

/-- The arc at a slot of a coupon, towards the inputs (`false`) or towards the outputs. -/
def sideArc (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.size c)) : Γ.Arc :=
  cond b (Γ.perm.symm ⟨c, j⟩) ⟨c, j⟩

/-- Its foot at this end is the slot. -/
theorem foot_sideArc (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.size c)) :
    Γ.foot (Γ.sideArc c b j) b = ⟨c, j⟩ := by
  cases b
  · rfl
  · exact Γ.perm.apply_symm_apply _

theorem continuousOn_half (a : Γ.Arc) (e : Bool) : ContinuousOn (Γ.half a e) (halfBox e) := by
  obtain ⟨D⟩ := nonempty_thickChart (Γ.isThick_arc a e)
  have hD : ContinuousOn (Γ.arc a e) box :=
    D.continuousOn.mono fun p hp => ⟨D.box_subset hp, box_subset_within _ hp⟩
  by_cases ha : a ∈ Γ.cut
  · refine ContinuousOn.congr (f := fun p : ℝ × ℝ × ℝ =>
      Γ.arc a e (p.1, cond e (2 * p.2.1) (2 * p.2.1 - 1), p.2.2)) ?_ fun p _ => Γ.half_of_mem ha e p
    refine hD.comp (Continuous.continuousOn (by cases e <;> simp only [cond] <;> fun_prop))
      fun p hp => ⟨hp.1.1, ?_, hp.1.2.2⟩
    obtain ⟨⟨-, ⟨h₀, h₁⟩, -⟩, h⟩ := hp
    cases e <;> simp only [cond_true, cond_false] at h ⊢ <;> constructor <;> linarith
  · exact (hD.mono fun p hp => hp.1).congr fun p _ => Γ.half_of_notMem ha e p

theorem isJoined_half (c : Fin Γ.coupons) (b : Bool) :
    IsJoined (Γ.coupon c) (fun j => Γ.half (Γ.sideArc c b j) b) b := by
  intro j s hs z hz
  obtain ⟨δ, hδ, h⟩ := Γ.arc_foot (Γ.sideArc c b j) b
  have key := h s hs z hz 0 (by simpa using hδ)
  rw [Γ.foot_sideArc] at key
  have he : Γ.half (Γ.sideArc c b j) b (s, cond b 0 1, z) =
      Γ.arc (Γ.sideArc c b j) b (s, cond b 0 1, z) := by
    by_cases ha : Γ.sideArc c b j ∈ Γ.cut
    · rw [Γ.half_of_mem ha]
      cases b <;> norm_num
    · exact Γ.half_of_notMem ha b _
  refine he.trans (Eq.trans ?_ (key.trans ?_)) <;> cases b <;> simp [RibbonGraphB.level]

theorem continuousOn_coupon (c : Fin Γ.coupons) : ContinuousOn (Γ.coupon c) box := by
  obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon c)
  exact C.continuousOn.mono fun p hp => ⟨C.box_subset hp, box_subset_within _ hp⟩

/-- **A sheet** of a coupon: the copy of its rectangle less the holes on the boxes. -/
def sheet (c : Fin Γ.coupons) (b : Bool) : C(couponPage (Γ.size c), W.W) :=
  ⟨fun z => sheetMap (Γ.size_pos c) (Γ.coupon c) (fun j => Γ.half (Γ.sideArc c b j) b) b z,
    continuousOn_iff_continuous_domRestrict.1 (continuousOn_sheetMap (Γ.size_pos c)
      (Γ.continuousOn_coupon c) (fun _ => Γ.continuousOn_half _ b) (Γ.isJoined_half c b))⟩

/-- The triangles on the sheets: a coupon, a sheet, a slot and a triangle of the slot. -/
abbrev Cell : Type :=
  Σ c : Fin Γ.coupons, Bool × Fin (Γ.size c) × Fin 4

/-- The triangle. -/
def cellFace (x : Γ.Cell) : C(stdSimplex ℝ (Fin 3), W.W) :=
  (Γ.sheet x.1 x.2.1).comp (stdFace (Γ.size_pos x.1) (cellTriangle x.2.2.1 x.2.2.2))

/-- The middle of the side between the corners `l` and `l'` of a triangle. -/
def cellSide (x : Γ.Cell) (l l' : Fin 3) : W.W :=
  Γ.cellFace x (edgeMiddle l l')

/-- The barycentre of a triangle. -/
def cellMiddle (x : Γ.Cell) : W.W :=
  Γ.cellFace x stdSimplex.barycenter

/-- The middle of the upper or the lower half of the slit of an arc, at its start (`false`) or at
its end. -/
def slitSide (a : Γ.Arc) (e upper : Bool) : W.W :=
  cond upper (Γ.cellSide ⟨(Γ.foot a e).1, e, (Γ.foot a e).2, 1⟩ 0 1)
    (Γ.cellSide ⟨(Γ.foot a e).1, e, (Γ.foot a e).2, 2⟩ 1 2)

end FurtherTheorems.GraphHQFT.CutGraph

end
