/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.RowMate
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.RowVector
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SlitCells

/-!
# The cells of a row

At the base of a coupon the covectors and vectors of a row of cells, composed with morphisms from or
to the colours of the slits, are the mates of a vector and of a covector of the row of strands.

## Main definitions

* `FurtherTheorems.GraphHQFT.strandObj`: the object of a strand.
* `FurtherTheorems.GraphHQFT.dualRowObj`, `FurtherTheorems.GraphHQFT.dualRowPairing`: the duals of a row.

## Main results

* `FurtherTheorems.GraphHQFT.comp_cellsCovector`, `FurtherTheorems.GraphHQFT.cellsVector_comp`: the rows.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal FieldTheoryResults.CouponRows FieldTheoryResults.SurgeryHQFT
open FurtherProofs.HQFTComparison
open CategoryTheory.PivotalCategoryB (scalarDim leftDualPairing)
open _root_.StateSum (slotsObj slotsObjIso cutObj)
open _root_.StateSum.Graded (labelDeg isLabelFamily_label)

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} {E : Finset G}

section Label

variable {T : R.FinLabel E → C} (P : ∀ j, ExactPairing (T j) (finObj R j))

open scoped Classical in
theorem rightMate_endTo (t v : R.FinLabel E) :
    letI := P v; letI := P t
    rightMate (T v) (finObj R v) (T t) (finObj R t) (endTo T t v) = fromSide (finObj R) t v := by
  by_cases h : v = t
  · subst h
    simp [endTo, fromSide, rightMate_id]
  · simp [endTo, fromSide, h, Ne.symm h, rightMate_zero]

open scoped Classical in
theorem rightMate_fromSide (t v : R.FinLabel E) :
    letI := P v; letI := P t
    rightMate (T t) (finObj R t) (T v) (finObj R v) (fromSide T t v) = endTo (finObj R) t v := by
  by_cases h : v = t
  · subst h
    simp [endTo, fromSide, rightMate_id]
  · simp [endTo, fromSide, h, Ne.symm h, rightMate_zero]

end Label

variable [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] {ι : Type}
  {hi lo : ι → R.FinLabel E} (hγ : γ.IsGFusion k)
  [IsIdempotentComplete C] (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  (V : ι → γ.GCentre)

/-- The object of a strand. -/
abbrev strandObj (s : G × ι) : C := (cr s.1 (V s.2)).pt.1

/-- The duals of a row of colours, the first one last. -/
def dualRowObj : List (G × ι) → C
  | [] => 𝟙_ C
  | s :: r => dualRowObj r ⊗ (strandObj cr V s)ᘁ

/-- The pairing of a row of colours with the row of their duals. -/
@[instance_reducible]
def dualRowPairing : ∀ r : List (G × ι),
    ExactPairing (rowObj (Crossing.structure' hγ.anchor cr) V r).1 (dualRowObj cr V r)
  | [] => (inferInstance : ExactPairing (𝟙_ C) (𝟙_ C))
  | s :: r =>
    letI := dualRowPairing r
    (inferInstance : ExactPairing
      (strandObj cr V s ⊗ (rowObj (Crossing.structure' hγ.anchor cr) V r).1)
      (dualRowObj cr V r ⊗ (strandObj cr V s)ᘁ))

section Mates

variable {T : R.FinLabel E → C} (P : ∀ j, ExactPairing (T j) (finObj R j)) {V}

open scoped Classical in
/-- **The covector of a row of cells** behind moved morphisms from the colours of the slits. -/
theorem comp_cellsCovector (q : ∀ a, finSlit R E hi lo a ⟶ V a)
    (X : ∀ (s : G × ι) (v : R.FinLabel E) (y : Cell (R.FinLabel E) ℕ),
      T v ⟶ strandObj cr V s ⊗ T y.side)
    (hX : ∀ s v y, letI := finStrandPairing R hi lo hγ cr s; letI := P v; letI := P y.side
      finObj R y.side ◁ rightMate (cr s.1 (finSlit R E hi lo s.2)).pt.1
          (cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualSlit hi lo s)) (strandObj cr V s)
          (strandObj cr V s)ᘁ
          (((Crossing.structure' hγ.anchor cr).action.F s.1).map (q s.2)).f ≫
        cellCovector (finObj R) (fun j => (finObj R j)ᘁ) (fun j => R.finTraceDual j) (finB R)
          (finB' R) R.isRepresentative (deg := labelDeg E)
          (isLabelFamily_label R.isRepresentative E).mem (dualSlit hi lo s) v y =
      scalarDim k (finObj R y.cut) • rightMate (T v) (finObj R v) (strandObj cr V s ⊗ T y.side)
        (finObj R y.side ⊗ (strandObj cr V s)ᘁ) (X s v y)) (t : R.FinLabel E) :
    ∀ (r : List (G × ι)) (v : R.FinLabel E) (l : List (Cell (R.FinLabel E) ℕ)),
    letI := finRowPairing hγ R cr E hi lo r; letI := dualRowPairing hγ cr V r
    letI := P v; letI := P t
    finObj R t ◁ rightMate (rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r).1
          (slotsObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualRow hi lo r) (𝟙_ C))
          (rowObj (Crossing.structure' hγ.anchor cr) V r).1 (dualRowObj cr V r)
          (rowMap (Crossing.structure' hγ.anchor cr) r fun _ => q).f ≫
        (slotsObjIso R.S (finObj R) (fun j => (finObj R j)ᘁ) (dualRow hi lo r) (finObj R t)).inv ≫
        cellsCovector (finObj R) (fun j => (finObj R j)ᘁ) (fun j => R.finTraceDual j) (finB R)
          (finB' R) R.isRepresentative (deg := labelDeg E)
          (isLabelFamily_label R.isRepresentative E).mem (dualRow hi lo r) v l
          (fromSide (finObj R) t) =
      (l.map fun y => scalarDim k (finObj R y.cut)).prod • rightMate (T v) (finObj R v)
        ((rowObj (Crossing.structure' hγ.anchor cr) V r).1 ⊗ T t) (finObj R t ⊗ dualRowObj cr V r)
        (rowVector (Crossing.structure' hγ.anchor cr) V T X t r v l)
  | [], v, [] => by
    have h := rightMate_endTo P t v
    let _ := P v
    let _ := P t
    have h₁ := rightMate_nilVector (t' := finObj R t) (v' := finObj R v) (endTo T t v)
    have h₂ : rightMate (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := rightMate_id _ _
    change finObj R t ◁ rightMate (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) ≫
        (ρ_ (finObj R t)).hom ≫ fromSide (finObj R) t v =
      (1 : k) • rightMate (T v) (finObj R v) (𝟙_ C ⊗ T t) (finObj R t ⊗ 𝟙_ C)
        (endTo T t v ≫ (λ_ (T t)).inv)
    rw [h₁, h₂, h]
    simp
  | [], v, y :: l => by
    let _ := P v
    let _ := P t
    let _ := dualRowPairing hγ cr V []
    have h : rightMate (T v) (finObj R v)
        ((rowObj (Crossing.structure' hγ.anchor cr) V []).1 ⊗ T t)
        (finObj R t ⊗ dualRowObj cr V []) 0 = 0 := rightMate_zero
    exact ((congrArg (_ ≫ ·) comp_zero).trans comp_zero).trans
      ((congrArg (_ • ·) h).trans (smul_zero _)).symm
  | s :: r, v, [] => by
    let _ := P v
    let _ := P t
    let _ := dualRowPairing hγ cr V (s :: r)
    have h : rightMate (T v) (finObj R v)
        ((rowObj (Crossing.structure' hγ.anchor cr) V (s :: r)).1 ⊗ T t)
        (finObj R t ⊗ dualRowObj cr V (s :: r)) 0 = 0 := rightMate_zero
    exact ((congrArg (_ ≫ ·) comp_zero).trans comp_zero).trans
      ((congrArg (_ • ·) h).trans (smul_zero _)).symm
  | s :: r, v, y :: l => by
    have ih := comp_cellsCovector q X hX t r y.side l
    rw [List.map_cons, List.prod_cons]
    exact @consCovector_eq C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (P t) (P y.side) (P v)
      (finStrandPairing R hi lo hγ cr s)
      (inferInstance : ExactPairing (strandObj cr V s) (strandObj cr V s)ᘁ)
      (finRowPairing hγ R cr E hi lo r) (dualRowPairing hγ cr V r) k _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ih (hX s v y)

open scoped Classical in
/-- **The vector of a row of cells** in front of moved morphisms to the colours of the slits. -/
theorem cellsVector_comp (p : ∀ a, V a ⟶ finSlit R E hi lo a)
    (Y : ∀ (s : G × ι) (v : R.FinLabel E) (y : Cell (R.FinLabel E) ℕ),
      strandObj cr V s ⊗ T y.side ⟶ T v)
    (hY : ∀ s v y, letI := finStrandPairing R hi lo hγ cr s; letI := P v; letI := P y.side
      cellVector (finObj R) (fun j => (finObj R j)ᘁ) (fun j => R.finTraceDual j) (finB R)
          (finB' R) R.isRepresentative (deg := labelDeg E)
          (isLabelFamily_label R.isRepresentative E).mem (dualSlit hi lo s) v y ≫
        finObj R y.side ◁ rightMate (strandObj cr V s) (strandObj cr V s)ᘁ
          (cr s.1 (finSlit R E hi lo s.2)).pt.1
          (cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualSlit hi lo s))
          (((Crossing.structure' hγ.anchor cr).action.F s.1).map (p s.2)).f =
      rightMate (strandObj cr V s ⊗ T y.side) (finObj R y.side ⊗ (strandObj cr V s)ᘁ) (T v)
        (finObj R v) (Y s v y)) (t : R.FinLabel E) :
    ∀ (r : List (G × ι)) (v : R.FinLabel E) (l : List (Cell (R.FinLabel E) ℕ)),
    letI := finRowPairing hγ R cr E hi lo r; letI := dualRowPairing hγ cr V r
    letI := P v; letI := P t
    cellsVector (finObj R) (fun j => (finObj R j)ᘁ) (fun j => R.finTraceDual j) (finB R)
          (finB' R) R.isRepresentative (deg := labelDeg E)
          (isLabelFamily_label R.isRepresentative E).mem (dualRow hi lo r) v l
          (endTo (finObj R) t) ≫
        (slotsObjIso R.S (finObj R) (fun j => (finObj R j)ᘁ) (dualRow hi lo r) (finObj R t)).hom ≫
        finObj R t ◁ rightMate (rowObj (Crossing.structure' hγ.anchor cr) V r).1
          (dualRowObj cr V r)
          (rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r).1
          (slotsObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualRow hi lo r) (𝟙_ C))
          (rowMap (Crossing.structure' hγ.anchor cr) r fun _ => p).f =
      rightMate ((rowObj (Crossing.structure' hγ.anchor cr) V r).1 ⊗ T t)
        (finObj R t ⊗ dualRowObj cr V r) (T v) (finObj R v)
        (rowCovector (Crossing.structure' hγ.anchor cr) V T Y t r v l)
  | [], v, [] => by
    have h := rightMate_fromSide P t v
    let _ := P v
    let _ := P t
    have h₁ := rightMate_nilCovector (t' := finObj R t) (v' := finObj R v) (fromSide T t v)
    have h₂ : rightMate (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) = 𝟙 (𝟙_ C) := rightMate_id _ _
    change endTo (finObj R) t v ≫ (ρ_ (finObj R t)).inv ≫
        finObj R t ◁ rightMate (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙_ C) (𝟙 (𝟙_ C)) =
      rightMate (𝟙_ C ⊗ T t) (finObj R t ⊗ 𝟙_ C) (T v) (finObj R v)
        ((λ_ (T t)).hom ≫ fromSide T t v)
    rw [h₁, h₂, h]
    simp
  | [], v, y :: l => by
    let _ := P v
    let _ := P t
    let _ := dualRowPairing hγ cr V []
    have h : rightMate ((rowObj (Crossing.structure' hγ.anchor cr) V []).1 ⊗ T t)
        (finObj R t ⊗ dualRowObj cr V []) (T v) (finObj R v) 0 = 0 := rightMate_zero
    exact zero_comp.trans h.symm
  | s :: r, v, [] => by
    let _ := P v
    let _ := P t
    let _ := dualRowPairing hγ cr V (s :: r)
    have h : rightMate ((rowObj (Crossing.structure' hγ.anchor cr) V (s :: r)).1 ⊗ T t)
        (finObj R t ⊗ dualRowObj cr V (s :: r)) (T v) (finObj R v) 0 = 0 := rightMate_zero
    exact zero_comp.trans h.symm
  | s :: r, v, y :: l => by
    exact @vectorCons_eq C _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (P t) (P y.side) (P v)
      (finStrandPairing R hi lo hγ cr s)
      (inferInstance : ExactPairing (strandObj cr V s) (strandObj cr V s)ᘁ)
      (finRowPairing hγ R cr E hi lo r) (dualRowPairing hγ cr V r) _ _ _ _ _ _ _
      (cellsVector_comp p Y hY t r y.side l) (hY s v y)

end Mates

end FurtherTheorems.GraphHQFT

end
