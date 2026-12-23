/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Exterior.RimPattern
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SheetCells
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Pattern

/-!
# The triangles of the strips of an upright graph are glued as those of its pages

The triangles of the pages of the coupons are glued along the slits, in the gaps between the slots,
and at the ends of the arcs.  The triangles of the strips that belong to them are glued along the
same sides.  So a point of the pages goes to one point of the strips.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.stripFace_eq`: points that coincide on the pages
  coincide on the strips.
-/

open Set RibbonGraphB
open Relation (EqvGen)
open FurtherTheorems.GraphHQFT (CutGraph backwards_apply)
open FieldTheoryResults.CutExterior

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)

/-! ### Sides of the triangles of the strips -/

/-- The side of a sheet on which a side of the triangle of a strip lies, by the kind of the triangle
and the opposite corner. -/
def side : Fin 4 → Fin 3 → SheetSide :=
  ![![.diagonal true, .stop true, .rim true], ![.rim false, .diagonal false, .stop false],
    ![.stop false, .diagonal false, .rim true], ![.rim false, .stop true, .diagonal true]]

theorem side_place (y : h.cutGraph.Cell) (p : Fin 3) :
    (side y.2.2.2 p).place (rises (h.stripCell y).1) = ((h.stripCell y).2, p.rev) := by
  obtain ⟨c, b, j, m⟩ := y
  have hρ := h.rises_leg c b j
  fin_cases m <;> simp only [stripCell, hρ] <;> fin_cases p <;> cases b <;> rfl

/-- A side of the triangle of a strip in the coordinates of its sheet. -/
theorem stripFace_side (y : h.cutGraph.Cell) (p : Fin 3) (u : stdSimplex ℝ (Fin 2)) :
    h.stripFace y (stdSimplex.map p.succAbove u) = sheet (h.stripCell y).1
      ((side y.2.2.2 p).point (rises (h.stripCell y).1) (stdSimplex.map Fin.rev u)) := by
  have e := SheetSide.sum_place (rises (h.stripCell y).1) (side y.2.2.2 p)
    (stdSimplex.map Fin.rev u)
  rw [h.side_place, stdSimplex.map_comp_apply] at e
  rw [← e, stripFace, backwards_apply, stdSimplex.map_comp_apply]
  exact congrArg (fun f => sheetFace (h.stripCell y).1 (rises (h.stripCell y).1) (h.stripCell y).2
    (stdSimplex.map f u)) (funext (Fin.rev_succAbove p))

/-- The sheet of the triangle of a strip with one of its sides. -/
def sheetSide (y : h.cutGraph.Cell) (p : Fin 3) : Γ.Flank × SheetSide :=
  ((h.stripCell y).1, side y.2.2.2 p)

/-- Triangles of strips agree on the common sides of their sheets. -/
theorem stripFace_eq_of_cross {y y' : h.cutGraph.Cell} {p p' : Fin 3}
    (e : cross (h.sheetSide y p) = some (h.sheetSide y' p')) (u : stdSimplex ℝ (Fin 2)) :
    h.stripFace y (stdSimplex.map p.succAbove u) =
      h.stripFace y' (stdSimplex.map p'.succAbove u) := by
  rw [stripFace_side, stripFace_side]
  exact sheet_cross rises e _

/-! ### Places on a coupon -/

/-- The next place on a coupon. -/
theorem next_leg {c : Fin Γ.coupons} {b b' : Bool} {j j' : Fin (Γ.legs c false).length} {o : Bool}
    (e : (nextSide ((h.leg c b j).2, o != b)).1 = (h.leg c b' j').2) :
    Leg.next (h.leg c b j, o) = (h.leg c b' j', !o) :=
  Prod.ext (congrArg (Sigma.mk c) e) (Leg.next_snd _)

/-- The arc at a place. -/
theorem tip_leg_fst (c : Fin Γ.coupons) (b : Bool) (j : Fin (Γ.legs c false).length) :
    (h.leg c b j).tip.1 = h.legEquiv false (bif b then h.perm.symm ⟨c, j⟩ else ⟨c, j⟩) := by
  cases b
  · rfl
  · exact (h.legEquiv_false_perm_symm c (j.cast (h.2 c).1.symm)).symm

/-! ### Glued sides -/

/-- A triangle of the double of a page as one of the page. -/
def cellOf (x : SheetCell h.byInputs) : h.cutGraph.Cell :=
  (sheetIndex h.byInputs).symm x

/-- The side of a slit belongs to the middle of the arc. -/
theorem sheetSide_slit (c : Fin Γ.coupons) (j : Fin (Γ.legs c false).length) (κ e : Bool) :
    h.sheetSide (h.cellOf ⟨c, (j, .inl κ), e⟩) (slitCorner κ) =
      (((h.leg c e j).tip, e == κ), .stop false) := by
  cases κ <;> cases e <;> rfl

/-- The side of a gap belongs to the middle of the coupon. -/
theorem sheetSide_gap (c : Fin Γ.coupons) (j : Fin (Γ.legs c false).length) (b e : Bool) :
    h.sheetSide (h.cellOf ⟨c, (j, .inr b), e⟩) 1 =
      (((h.leg c e j).tip, b != e), .stop true) := by
  cases b <;> cases e <;> rfl

/-- **Slits**: the sheets meet in the middle of the arc. -/
theorem cross_slit (c : Fin Γ.coupons) (j : Fin (Γ.legs c false).length) (κ e : Bool) :
    cross (h.sheetSide (h.cellOf ⟨c, (j, .inl κ), e⟩) (slitCorner κ)) =
      some (h.sheetSide
        (h.cellOf (slitPartner h.byInputs ⟨c, (j, .inl κ), e⟩)) (slitCorner κ)) := by
  let a : h.byInputs.Arc := cond e (h.perm.symm ⟨c, j⟩) (h.perm ⟨c, j⟩)
  have htip : (h.leg a.1 (!e) a.2).tip = ((h.leg c e j).tip.1, !(h.leg c e j).tip.2) := by
    refine Prod.ext ((h.tip_leg_fst _ _ _).trans (Eq.trans ?_ (h.tip_leg_fst c e j).symm))
      ((h.tip_leg_snd _ _ _).trans (congrArg (!·) (h.tip_leg_snd c e j).symm))
    cases e
    · exact congrArg (h.legEquiv false) (h.perm.symm_apply_apply ⟨c, j⟩)
    · rfl
  refine (congrArg cross (h.sheetSide_slit c j κ e)).trans
    (Eq.trans ?_ (congrArg some (h.sheetSide_slit a.1 a.2 κ (!e))).symm)
  rw [htip]
  cases κ <;> cases e <;> rfl

/-- **Gaps**: the sheets meet in the middle of the coupon. -/
theorem cross_gap (c : Fin Γ.coupons) (j : Fin (Γ.legs c false).length) (b e : Bool) :
    cross (h.sheetSide (h.cellOf ⟨c, (j, .inr b), e⟩) 1) = some (h.sheetSide
      (h.cellOf ⟨c, (wholeSegment (h.byInputs.size_pos c)).across j b e⟩) 1) := by
  have key : ∀ {j' : Fin (Γ.legs c false).length} {b' e' : Bool},
      (wholeSegment (h.byInputs.size_pos c)).across j b e = ((j', .inr b'), e') →
      (nextSide ((h.leg c e j).2, b)).1 = (h.leg c e' j').2 → (b' != e') = !(b != e) →
      cross (h.sheetSide (h.cellOf ⟨c, (j, .inr b), e⟩) 1) = some (h.sheetSide
        (h.cellOf ⟨c, (wholeSegment (h.byInputs.size_pos c)).across j b e⟩) 1) := by
    intro j' b' e' ha hn hs
    have hn' : Leg.next (h.leg c e j, b != e) = (h.leg c e' j', !(b != e)) :=
      h.next_leg (by rwa [show ((b != e) != e) = b by cases b <;> cases e <;> rfl])
    rw [ha]
    refine (congrArg cross (h.sheetSide_gap c j b e)).trans
      (((cross_leg (h.leg c e j, b != e)).trans ?_).trans
        (congrArg some (h.sheetSide_gap c j' b' e')).symm)
    rw [hn', hs]
  have hn : ∀ b, (Γ.legs c b).length = (Γ.legs c false).length := by
    rintro (_ | _)
    exacts [rfl, (h.2 c).1]
  have h₀ : 0 < (Γ.legs c !e).length := (h.2 c).2.trans_eq (hn !e).symm
  have hlt := j.isLt
  cases b
  · by_cases hj : 0 < (j : ℕ)
    · exact key (if_pos hj) (congrArg Prod.fst (if_pos hj)) (by cases e <;> rfl)
    · refine key (if_neg hj) ((congrArg Prod.fst ((if_neg hj).trans (dif_pos h₀))).trans ?_)
        (by cases e <;> rfl)
      exact congrArg (Sigma.mk !e) (Fin.ext (show 0 = (j : ℕ) by omega))
  · by_cases hj : (j : ℕ) + 1 < (Γ.legs c false).length
    · exact key (dif_pos hj) (congrArg Prod.fst (dif_pos (hj.trans_eq (hn e).symm)))
        (by cases e <;> rfl)
    · refine key (dif_neg hj) ((congrArg Prod.fst
        ((dif_neg fun h' => hj (h'.trans_eq (hn e))).trans (dif_pos h₀))).trans ?_)
        (by cases e <;> rfl)
      refine congrArg (Sigma.mk !e) (Fin.ext (show (Γ.legs c !e).length - 1 = (j : ℕ) from ?_))
      rw [hn]
      omega

/-- **Glued sides** of triangles of pages are glued sides of triangles of strips. -/
theorem cross_sheetMate (a : SheetCell h.byInputs × Fin 3) :
    cross (h.sheetSide (h.cellOf a.1) a.2) =
      some (h.sheetSide (h.cellOf (sheetMate h.byInputs a).1) (sheetMate h.byInputs a).2) := by
  obtain ⟨⟨c, ⟨j, κ⟩, e⟩, p⟩ := a
  rcases κ with κ | b
  · by_cases hp : p = slitCorner κ
    · subst hp
      rw [sheetMate_of_none h.byInputs ((glueEdge_eq_none_iff _ _ _).2 ⟨κ, rfl, rfl⟩)]
      exact h.cross_slit c j κ e
    · cases κ <;> fin_cases p <;> first | exact absurd rfl hp | (cases e <;> rfl)
  · by_cases hp : p = 1
    · subst hp
      exact h.cross_gap c j b e
    · fin_cases p <;> first | exact absurd rfl hp | (cases b <;> cases e <;> rfl)

/-- **The triangles of the strips are glued** where those of the pages are. -/
theorem stripFace_eq {y y' : h.cutGraph.Cell} {q q' : stdSimplex ℝ (Fin 3)}
    (e : h.cutGraph.cellFace y q = h.cutGraph.cellFace y' q') :
    h.stripFace y q = h.stripFace y' q' := by
  have hx : ∀ (y : h.cutGraph.Cell) q, h.cutGraph.cellFace y q =
      sheetPoint h.byInputs (sheetIndex h.byInputs y) q := fun y q =>
    (CutGraph.sheet_ofUncut h.byInputs _ _ _).trans
      (congrArg (fun j => rimPoint h.byInputs y.1 y.2.1 (stdFace (h.byInputs.size_pos _) j q : ℂ))
        (cellStd_cellKind (h.byInputs.size_pos _) y.2.2.1 y.2.2.2)).symm
  have key : ∀ z z', EqvGen (SheetStep h.byInputs) z z' →
      h.stripFace (h.cellOf z.1) z.2 = h.stripFace (h.cellOf z'.1) z'.2 := by
    intro z z' hz
    induction hz with
    | rel z z' hz =>
      obtain ⟨k, u, hu, rfl⟩ := hz
      rw [hu]
      exact h.stripFace_eq_of_cross (h.cross_sheetMate (z.1, k)) u
    | refl z => rfl
    | symm z z' _ ih => exact ih.symm
    | trans z z' z'' _ _ ih ih' => exact ih.trans ih'
  have hc : ∀ y, h.cellOf (sheetIndex h.byInputs y) = y :=
    (sheetIndex h.byInputs).symm_apply_apply
  rw [hx, hx] at e
  exact (congrArg (fun y => h.stripFace y q) (hc y)).symm.trans
    ((key _ _ (eqvGen_of_sheetPoint_eq h.byInputs e)).trans
      (congrArg (fun y => h.stripFace y q') (hc y')))

end FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

end
