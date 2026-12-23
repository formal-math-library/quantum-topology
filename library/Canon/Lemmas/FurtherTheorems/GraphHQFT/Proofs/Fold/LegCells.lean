/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.GraphWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SheetCells
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SlotLabels

/-!
# Pages and strips of an upright graph

At each place on a coupon, the pages of an upright graph and its strips meet in the same four
triangles. So the labels on the pages are those on the triangles of the strips.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.slotOf`: the triangles at a place on a coupon.
* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.arcOf`: the strands are the arcs.
* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.sides`,
  `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.legCell`: the labels on them.
* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.legLabel`: the element and the strand at a place on
  a coupon.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.cellFace_slotOf`: the labels are the same.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Grading DefectTQFT HQFT HQFT.StateSum
open FieldTheoryResults.CouponRows (Cell)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open FurtherTheorems.GraphHQFT (cellNumber)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)

/-- The triangles of a page at a place on a coupon. -/
def slotOf (l : Γ.Leg) (m : Fin 4) : h.cutGraph.Cell :=
  ⟨l.1, l.2.1, l.2.2.cast (by obtain ⟨c, _ | _, j⟩ := l; exacts [rfl, (h.2 c).1]), m⟩

theorem stripCell_slotOf (l : Γ.Leg) (near o : Bool) :
    h.stripCell (h.slotOf l (cellNumber near (bif l.2.1 then !o else o))) =
      ((l.tip, !o), near) := by
  obtain ⟨c, _ | _, j⟩ := l <;> cases near <;> cases o <;> rfl

/-- The strands are the arcs. -/
def arcOf : h.cutGraph.Strand ≃ Fin Γ.arcs :=
  (FurtherTheorems.GraphHQFT.CutGraph.uncutStrand h.byInputs).symm.trans (h.legEquiv false)

theorem arcOf_strand (a : h.cutGraph.Arc) (e : Bool) :
    h.arcOf (h.cutGraph.strand a e) = h.legEquiv false a :=
  congrArg (fun r : h.cutGraph.Strand => h.legEquiv false r.1.1)
    (FurtherTheorems.GraphHQFT.CutGraph.strand_ofUncut h.byInputs a e)

variable {J I₀ : Type*}

/-- The labels on the pages of a coupon, from left to right. -/
def sides (χ : W.W → J) (c : Fin Γ.coupons) (top : Bool) : Fin ((Γ.legs c top).length + 1) → J :=
  fun l => h.cutGraph.pageSides χ c top
    (l.cast (congrArg (· + 1) (by cases top; exacts [rfl, (h.2 c).1])))

/-- The labels and states of the cell at a place on a coupon. -/
def legCell (χ : W.W → J) (s : W.W → I₀) (l : Γ.Leg) : Cell J I₀ :=
  h.cutGraph.slotCell χ s l.1 l.2.1 (h.slotOf l 0).2.2.1

theorem side_legCell (χ : W.W → J) (s : W.W → I₀) (l : Γ.Leg) :
    (h.legCell χ s l).side = h.sides χ l.1 l.2.1 l.2.2.succ :=
  rfl

theorem sides_zero (χ : W.W → J) (c : Fin Γ.coupons) :
    h.sides χ c true 0 = h.sides χ c false 0 := by
  have key (top : Bool) : h.sides χ c top 0 = h.cutGraph.pageSides χ c top 0 :=
    congrArg (h.cutGraph.pageSides χ c top) (Fin.cast_zero _)
  exact (key true).trans
    ((Fin.cons_zero _ _).trans ((Fin.cons_zero _ _).symm.trans (key false).symm))

theorem sides_last (χ : W.W → J) (c : Fin Γ.coupons) :
    h.sides χ c false (Fin.last _) = h.sides χ c true (Fin.last _) := by
  refine (h.cutGraph.pageSides_last χ c).trans (congrArg (h.cutGraph.pageSides χ c true) ?_)
  exact Fin.ext (h.2 c).1.symm

/-- The states on the triangles of the pages are those on the triangles of the strips. -/
theorem state_slotOf (χ : W.W → J) (s : W.W → ℕ) :
    (fun (l : Γ.Leg) near o => s (h.cutGraph.cellFace
      (h.slotOf l (cellNumber near (bif l.2.1 then !o else o))) stdSimplex.barycenter)) =
    foldState (h.legCell χ s) :=
  rfl

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] {S : BraidedGCrossed k G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {g : C(↥h.cutGraph.supportᶜ, X)} (u : h.cutGraph.Colouring S φ g)

/-- The label of an arc at its place on a coupon: the element by which its track differs from that
of the coupon, and the strand. -/
def legLabel : Γ.Leg → G × h.cutGraph.Strand
  | ⟨c, false, j⟩ => (u.inElem c j, h.cutGraph.strand ⟨c, j⟩ false)
  | ⟨c, true, j⟩ => (u.outElem c (j.cast (h.2 c).1),
      h.cutGraph.strand (h.cutGraph.perm.symm ⟨c, j.cast (h.2 c).1⟩) true)

theorem slitSide_legLabel (l : Γ.Leg) (d : Bool) :
    h.cutGraph.slitSide (legLabel h u l).2.1.1 (legLabel h u l).2.1.2 d =
      h.cutGraph.slitSide (h.cutGraph.sideArc l.1 l.2.1 (h.slotOf l 0).2.2.1) l.2.1 d := by
  obtain ⟨c, _ | _, j⟩ := l
  · exact h.cutGraph.slitSide_strand _ _ _
  · exact h.cutGraph.slitSide_strand _ _ _

theorem arcOf_legLabel (l : Γ.Leg) : h.arcOf (legLabel h u l).2 = l.tip.1 := by
  obtain ⟨c, _ | _, j⟩ := l
  · exact h.arcOf_strand _ _
  · exact (h.arcOf_strand _ _).trans (h.legEquiv_false_perm_symm c j)

/-- **The labels on the pages** are those on the triangles of the strips. -/
theorem cellFace_slotOf (χ : W.W → J) (s : W.W → ℕ) (l : Γ.Leg) (near o : Bool) (i : Fin 3) :
    χ (h.cutGraph.cellFace (h.slotOf l (cellNumber near (bif l.2.1 then !o else o)))
        (sideMiddlePoint i.rev)) =
      foldLabel (h.sides χ) (h.legCell χ s)
        (fun l => χ (h.cutGraph.slitSide (legLabel h u l).2.1.1 (legLabel h u l).2.1.2 true))
        (fun l => χ (h.cutGraph.slitSide (legLabel h u l).2.1.1 (legLabel h u l).2.1.2 false))
        l near o i := by
  refine (h.cutGraph.cellFace_sideMiddlePoint χ s _ _ _ _ _).trans ?_
  rw [foldLabel, slitSide_legLabel, slitSide_legLabel]
  rfl

end FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

end
