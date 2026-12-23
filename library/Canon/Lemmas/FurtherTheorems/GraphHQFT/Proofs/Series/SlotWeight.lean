/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.CouponWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotMate
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotRow

/-!
# The weight of a coupon next to a coupon with one slot

The weight of the composite of a coupon with a morphism at one strand is a sum over the cells of the
slot between the two.

## Main definitions

* `FurtherTheorems.GraphHQFT.cellsWeight`: the weight of a coupon over the dimensions of the cuts.

## Main results

* `FurtherTheorems.GraphHQFT.cellsWeight_comp_placeHom`: a morphism at one strand last.
* `FurtherTheorems.GraphHQFT.cellsWeight_placeHom_comp`: a morphism at one strand first.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.TetraSystem

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FieldTheoryResults.CouponWeights FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple
open _root_.StateSum (slotsObj scalarTraceForm)

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} {ι : Type} (hγ : γ.IsGFusion k) [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {hi lo : ι → R.Label} {r r' : List (G × ι)}
  (f : rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r ⟶
    rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r')

/-- **The weight of a coupon over the dimensions of the cuts** of the cells `l'` above it. -/
def cellsWeight [Finite ι] (v t : R.Label) (l l' : List (Cell R.Label ℕ)) : k :=
  couponWeight hγ cr f v t l l' * (l'.map fun y => R.weight y.cut).prod⁻¹

open scoped Classical in
/-- The weight in a finite set of degrees that has those at the coupon. -/
theorem cellsWeight_incl [Finite ι] {E : Finset G} (hE : ∀ a, (hi a).1 ∈ E ∧ (lo a).1 ∈ E)
    (hr : ∀ s ∈ r, s.1⁻¹ ∈ E) (v t : R.FinLabel E) (l l' : List (Cell (R.FinLabel E) ℕ)) :
    cellsWeight hγ cr f (R.incl E v) (R.incl E t) (l.map (Cell.map (R.incl E)))
        (l'.map (Cell.map (R.incl E))) =
      slotsFactor R.isRepresentative (fun j => R.finTraceDual j)
        (fun a b e => R.B (R.incl E a) (R.incl E b) (R.incl E e))
        (fun a b e => R.B' (R.incl E a) (R.incl E b) (R.incl E e))
        (deg := _root_.StateSum.Graded.labelDeg E)
        (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative E).mem
        (rowMate hγ R cr E (fun a => labelIn (hi a) (hE a).1) (fun a => labelIn (lo a) (hE a).2)
          r r' f) v t l l' := by
  have hmem : ∀ j : R.FinLabel E, (R.incl E j).1 ∈ E := fun j => j.1.2
  have hfin : ∀ j₀ j, finLabel R E j₀ (R.incl E j) = j := fun j₀ j => by
    simp only [finLabel, dif_pos (hmem j)]
    rfl
  have hmap : ∀ j₀ (l : List (Cell (R.FinLabel E) ℕ)),
      (l.map (Cell.map (R.incl E))).map (Cell.map (finLabel R E j₀)) = l := fun j₀ l => by
    rw [List.map_map]
    refine (List.map_congr_left fun y _ => ?_).trans (List.map_id l)
    simp only [Function.comp_apply, Cell.map, hfin]
    rfl
  rw [cellsWeight, couponWeight_eq hγ cr f hE hr (hmem v) (hmem t) (fun y hy j hj => ?_) v, hfin,
    hfin, hmap, hmap, List.map_map]
  · refine Eq.trans ?_ (segPairing_mul_inv_cuts R.isRepresentative (fun j => R.finTraceDual j)
      (_root_.StateSum.Graded.isLabelFamily_label R.isRepresentative E).mem
      (fun a => labelIn (hi a) (hE a).1) (fun a => labelIn (lo a) (hE a).2) (fun _ : Fin 1 => r)
      (fun _ => r') (fun _ => 1) (fun _ => rowMate hγ R cr E (fun a => labelIn (hi a) (hE a).1)
        (fun a => labelIn (lo a) (hE a).2) r r' f) 0 v t l l')
    refine congrArg (fun l => _ * (List.prod l)⁻¹) (List.map_congr_left fun y _ => ?_)
    exact R.weight_eq_scalarTraceForm _
  · rw [← List.map_append] at hy
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    simp only [Cell.labels, Cell.map, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl <;> exact hmem _

section Compose

variable [Finite ι] {E : Finset G} (hE : ∀ a, (hi a).1 ∈ E ∧ (lo a).1 ∈ E)
  (hinv : ∀ g ∈ E, g⁻¹ ∈ E) {N : ℕ}
  (hN : ∀ a b c : R.FinLabel E, R.rank (R.incl E a) (R.incl E b) (R.incl E c) ≤ N) {x y : G × ι}
  (h : ((Crossing.structure' hγ.anchor cr).action.F x.1).obj (slit hi lo x.2) ⟶
    ((Crossing.structure' hγ.anchor cr).action.F y.1).obj (slit hi lo y.2))
  {r₁ r₂ : List (G × ι)} (v t : R.FinLabel E) {l l₁ l₂ : List (Cell (R.FinLabel E) ℕ)}
  (hl : l₁.length = r₁.length) (c : Cell (R.FinLabel E) ℕ)

/-- The cell of a slot among all labels. -/
abbrev SlotCell.among (b : R.FinLabel E) (z : SlotCell (R.FinLabel E) (Fin N)) : Cell R.Label ℕ :=
  ((z.cell b).mapState Fin.val).map (R.incl E)

/-- The dimensions of the sides at the ends of a slit. -/
def sideDims (y : Cell R.Label ℕ) : k :=
  R.weight y.upLeft * R.weight y.upRight * R.weight y.downLeft * R.weight y.cut

include hinv hN hl in
open scoped Classical in
/-- **The weight of a coupon with a morphism at one strand last.** -/
theorem cellsWeight_comp_placeHom
    (f : rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) (r₁ ++ x :: r₂))
    (hr : ∀ s ∈ r, s.1⁻¹ ∈ E) (hx : x.1⁻¹ ∈ E)
    (hc : IsCellsCovered (_root_.StateSum.Graded.label R.S E) γ (_root_.StateSum.Graded.labelDeg E)
      [dualSlit (fun a => labelIn (hi a) (hE a).1) (fun a => labelIn (lo a) (hE a).2)
        (moveLabel 1 x)] (_root_.StateSum.Graded.labelDeg E c.side)) :
    cellsWeight hγ cr (f ≫ placeHom _ _ r₂ h r₁) (R.incl E v) (R.incl E t)
        ((l₁ ++ c :: l₂).map (Cell.map (R.incl E))) (l.map (Cell.map (R.incl E))) =
      ∑ z : SlotCell (R.FinLabel E) (Fin N), sideDims (z.among c.side) *
        cellsWeight hγ cr (placeHom (Crossing.structure' hγ.anchor cr) (slit hi lo) [] h [])
          (R.incl E (endSide v l₁)) (R.incl E c.side) [c.map (R.incl E)] [z.among c.side] *
        cellsWeight hγ cr f (R.incl E v) (R.incl E t)
          (l₁.map (Cell.map (R.incl E)) ++ z.among c.side :: l₂.map (Cell.map (R.incl E)))
          (l.map (Cell.map (R.incl E))) := by
  have hL := _root_.StateSum.Graded.isLabelFamily_label R.isRepresentative E
  let hi' : ι → R.FinLabel E := fun a => labelIn (hi a) (hE a).1
  let lo' : ι → R.FinLabel E := fun a => labelIn (lo a) (hE a).2
  refine (cellsWeight_incl hγ cr _ hE hr _ _ _ _).trans ?_
  refine (congrArg (fun m => slotsFactor R.isRepresentative (fun j => R.finTraceDual j)
    (fun a b e => R.B (R.incl E a) (R.incl E b) (R.incl E e))
    (fun a b e => R.B' (R.incl E a) (R.incl E b) (R.incl E e)) hL.mem m v t (l₁ ++ c :: l₂) l)
    ((rowMate_comp hγ R cr E hi' lo' f (placeHom _ _ r₂ h r₁)).trans
      (congrArg (· ≫ _) (rowMate_placeHom hγ R cr E hi' lo' h r₂ r₁)))).trans ?_
  refine (slotsFactor_slotHom_comp (_root_.StateSum.Graded.label R.S E)
    (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) hi' lo' (fun j => R.finTraceDual j)
    R.isRepresentative hL.mem (strandMate hγ R cr E hi' lo' h)
    hL (R.covers_inv hinv) (Fin.val : Fin N → ℕ) (fun a b c => R.isDualPair_cutoff (hN a b c))
    (fun _ _ a b => _root_.StateSum.scalarTraceForm_comp_comm k a b)
    (fun j => _root_.StateSum.Graded.tr_id_ne_zero hL hγ j) v t hl c _ hc).trans ?_
  refine Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · simp only [sideDims, R.weight_eq_scalarTraceForm]
    rfl
  · refine Eq.trans ?_ (cellsWeight_incl hγ cr (placeHom _ _ [] h []) hE (by simpa using hx)
      (endSide v l₁) c.side [c] [(z.cell c.side).mapState Fin.val]).symm
    exact congrArg (fun m => slotsFactor R.isRepresentative (fun j => R.finTraceDual j)
      (fun a b e => R.B (R.incl E a) (R.incl E b) (R.incl E e))
      (fun a b e => R.B' (R.incl E a) (R.incl E b) (R.incl E e)) hL.mem m (endSide v l₁) c.side [c]
      [(z.cell c.side).mapState Fin.val]) (rowMate_placeHom hγ R cr E hi' lo' h [] []).symm
  · refine (cellsWeight_incl hγ cr f hE hr v t _ l).symm.trans ?_
    rw [List.map_append, List.map_cons]

include hinv hN hl in
open scoped Classical in
/-- **The weight of a coupon with a morphism at one strand first.** -/
theorem cellsWeight_placeHom_comp
    (f : rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) (r₁ ++ y :: r₂) ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (slit hi lo) r)
    (hr : ∀ s ∈ r₁ ++ r₂, s.1⁻¹ ∈ E) (hx : x.1⁻¹ ∈ E) (hy : y.1⁻¹ ∈ E)
    (hc : IsCellsCovered (_root_.StateSum.Graded.label R.S E) γ (_root_.StateSum.Graded.labelDeg E)
      [dualSlit (fun a => labelIn (hi a) (hE a).1) (fun a => labelIn (lo a) (hE a).2)
        (moveLabel 1 y)] (_root_.StateSum.Graded.labelDeg E c.side)) :
    cellsWeight hγ cr (placeHom _ _ r₂ h r₁ ≫ f) (R.incl E v) (R.incl E t)
        (l.map (Cell.map (R.incl E))) ((l₁ ++ c :: l₂).map (Cell.map (R.incl E))) =
      ∑ z : SlotCell (R.FinLabel E) (Fin N), sideDims (z.among c.side) *
        cellsWeight hγ cr (placeHom (Crossing.structure' hγ.anchor cr) (slit hi lo) [] h [])
          (R.incl E (endSide v l₁)) (R.incl E c.side) [z.among c.side] [c.map (R.incl E)] *
        cellsWeight hγ cr f (R.incl E v) (R.incl E t) (l.map (Cell.map (R.incl E)))
          (l₁.map (Cell.map (R.incl E)) ++ z.among c.side :: l₂.map (Cell.map (R.incl E))) := by
  have hL := _root_.StateSum.Graded.isLabelFamily_label R.isRepresentative E
  let hi' : ι → R.FinLabel E := fun a => labelIn (hi a) (hE a).1
  let lo' : ι → R.FinLabel E := fun a => labelIn (lo a) (hE a).2
  have hmem : ∀ z : G × ι, z.1⁻¹ ∈ E → ∀ s ∈ r₁ ++ z :: r₂, s.1⁻¹ ∈ E := fun z hz s hs => by
    simp only [List.mem_append, List.mem_cons] at hs hr
    rcases hs with h | rfl | h
    exacts [hr s (.inl h), hz, hr s (.inr h)]
  refine (cellsWeight_incl hγ cr _ hE (hmem x hx) _ _ _ _).trans ?_
  refine (congrArg (fun m => slotsFactor R.isRepresentative (fun j => R.finTraceDual j)
    (fun a b e => R.B (R.incl E a) (R.incl E b) (R.incl E e))
    (fun a b e => R.B' (R.incl E a) (R.incl E b) (R.incl E e)) hL.mem m v t l (l₁ ++ c :: l₂))
    ((rowMate_comp hγ R cr E hi' lo' (placeHom _ _ r₂ h r₁) f).trans
      (congrArg (_ ≫ ·) (rowMate_placeHom hγ R cr E hi' lo' h r₂ r₁)))).trans ?_
  refine (slotsFactor_comp_slotHom (_root_.StateSum.Graded.label R.S E)
    (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) hi' lo' (fun j => R.finTraceDual j)
    R.isRepresentative hL.mem (strandMate hγ R cr E hi' lo' h)
    hL (R.covers_inv hinv) (Fin.val : Fin N → ℕ) (fun a b c => R.isDualPair_cutoff (hN a b c))
    (fun _ _ a b => _root_.StateSum.scalarTraceForm_comp_comm k a b)
    (fun j => _root_.StateSum.Graded.tr_id_ne_zero hL hγ j) v t hl c _ hc).trans ?_
  refine Finset.sum_congr rfl fun z _ => congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · simp only [sideDims, R.weight_eq_scalarTraceForm]
    rfl
  · refine Eq.trans ?_ (cellsWeight_incl hγ cr (placeHom _ _ [] h []) hE (by simpa using hx)
      (endSide v l₁) c.side [(z.cell c.side).mapState Fin.val] [c]).symm
    exact congrArg (fun m => slotsFactor R.isRepresentative (fun j => R.finTraceDual j)
      (fun a b e => R.B (R.incl E a) (R.incl E b) (R.incl E e))
      (fun a b e => R.B' (R.incl E a) (R.incl E b) (R.incl E e)) hL.mem m (endSide v l₁) c.side
      [(z.cell c.side).mapState Fin.val] [c]) (rowMate_placeHom hγ R cr E hi' lo' h [] []).symm
  · refine (cellsWeight_incl hγ cr f hE (hmem y hy) v t l _).symm.trans ?_
    rw [List.map_append, List.map_cons]

end Compose

end FurtherTheorems.GraphHQFT

end
