/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.RowPairing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Track.Kernel

/-!
# The weight of a coupon between slits

The weight of a coupon with a morphism through the colours of the slits is the trace of the morphism
between the vector of the row below and the covector of the row above.

## Main results

* `FurtherTheorems.GraphHQFT.segPairing_eq_trace`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal FieldTheoryResults.CouponRows FieldTheoryResults.SurgeryHQFT
open FurtherProofs.HQFTComparison
open CategoryTheory.PivotalCategoryB (scalarDim leftDualPairing)
open _root_.StateSum (slotsObj scalarTraceForm cutObj)
open _root_.StateSum.Graded (labelDeg isLabelFamily_label)

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]

theorem trace_of_mates {t t' v v' W W' W₀' Z Z' Z₀' A B : C} [ExactPairing t t']
    [ExactPairing v v'] [ExactPairing W W'] [ExactPairing Z Z']
    {c : v' ⟶ A} {i : A ⟶ t' ⊗ Z₀'} {mp : Z₀' ⟶ Z'} {f : W ⟶ Z} {mq : W' ⟶ W₀'}
    {j : t' ⊗ W₀' ⟶ B} {z : B ⟶ v'} {x : v ⟶ W ⊗ t} {y : Z ⊗ t ⟶ v} {d : k}
    (hy : c ≫ i ≫ t' ◁ mp = rightMate (Z ⊗ t) (t' ⊗ Z') v v' y)
    (hx : t' ◁ mq ≫ j ≫ z = d • rightMate v v' (W ⊗ t) (t' ⊗ W') x) :
    scalarTraceForm k v' ((c ≫ i ≫ t' ◁ (mp ≫ rightMate W W' Z Z' f ≫ mq) ≫ j) ≫ z) =
      d * scalarTraceForm k v (x ≫ f ▷ t ≫ y) := by
  have h : (c ≫ i ≫ t' ◁ (mp ≫ rightMate W W' Z Z' f ≫ mq) ≫ j) ≫ z =
      (c ≫ i ≫ t' ◁ mp) ≫ t' ◁ rightMate W W' Z Z' f ≫ t' ◁ mq ≫ j ≫ z := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h, hy, hx, Linear.comp_smul, Linear.comp_smul, map_smul, smul_eq_mul,
    ← rightMate_whiskerRight f t t', ← rightMate_comp, ← rightMate_comp, Category.assoc,
    scalarTraceForm_rightMate]

variable {γ : Grading G C} {R : Reps k γ} {E : Finset G}
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] {ι : Type}
  {hi lo : ι → R.FinLabel E} (hγ : γ.IsGFusion k)
  [IsIdempotentComplete C] (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)
  {V : ι → γ.GCentre} {T : R.FinLabel E → C} (P : ∀ j, ExactPairing (T j) (finObj R j))

open scoped Classical in
/-- **The weight of a coupon between slits** is the trace of the composite of the vectors of its
strands. -/
theorem segPairing_eq_trace (q : ∀ a, finSlit R E hi lo a ⟶ V a)
    (p : ∀ a, V a ⟶ finSlit R E hi lo a)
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
        (finObj R y.side ⊗ (strandObj cr V s)ᘁ) (X s v y))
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
        (finObj R v) (Y s v y)) {r r' : List (G × ι)}
    (f : rowObj (Crossing.structure' hγ.anchor cr) V r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) V r') (v t : R.FinLabel E)
    (l l' : List (Cell (R.FinLabel E) ℕ)) :
    segPairing (finObj R) (fun j => (finObj R j)ᘁ) (fun j => R.finTraceDual j) (finB R)
        (finB' R) R.isRepresentative (deg := labelDeg E)
        (isLabelFamily_label R.isRepresentative E).mem hi lo (fun _ : Fin 1 => r) (fun _ => r')
        (fun _ => 1) (fun _ => rowMate hγ R cr E hi lo r r' (rowMap _ r (fun _ => q) ≫ f ≫
          rowMap _ r' fun _ => p)) 0 v t l l' =
      (l'.map fun y => scalarDim k (finObj R y.cut)).prod * scalarTraceForm k (T v)
        (rowVector (Crossing.structure' hγ.anchor cr) V T X t (r.map (moveLabel 1)) v l' ≫
          (movedHom (Crossing.structure' hγ.anchor cr) 1 f).f ▷ T t ≫
          rowCovector (Crossing.structure' hγ.anchor cr) V T Y t (r'.map (moveLabel 1)) v l) := by
  let _ := finRowPairing hγ R cr E hi lo (r.map (moveLabel 1))
  let _ := finRowPairing hγ R cr E hi lo (r'.map (moveLabel 1))
  let _ := dualRowPairing hγ cr V (r.map (moveLabel 1))
  let _ := dualRowPairing hγ cr V (r'.map (moveLabel 1))
  have hm : rowMate hγ R cr E hi lo r r' (rowMap _ r (fun _ => q) ≫ f ≫
      rowMap _ r' fun _ => p) =
      rightMate (rowObj (Crossing.structure' hγ.anchor cr) V (r'.map (moveLabel 1))).1
          (dualRowObj cr V (r'.map (moveLabel 1)))
          (rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) (r'.map (moveLabel 1))).1
          (slotsObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualRow hi lo (r'.map (moveLabel 1)))
            (𝟙_ C))
          (rowMap (Crossing.structure' hγ.anchor cr) (r'.map (moveLabel 1)) fun _ => p).f ≫
        rightMate (rowObj (Crossing.structure' hγ.anchor cr) V (r.map (moveLabel 1))).1
          (dualRowObj cr V (r.map (moveLabel 1)))
          (rowObj (Crossing.structure' hγ.anchor cr) V (r'.map (moveLabel 1))).1
          (dualRowObj cr V (r'.map (moveLabel 1)))
          (movedHom (Crossing.structure' hγ.anchor cr) 1 f).f ≫
        rightMate (rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo)
            (r.map (moveLabel 1))).1
          (slotsObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualRow hi lo (r.map (moveLabel 1)))
            (𝟙_ C))
          (rowObj (Crossing.structure' hγ.anchor cr) V (r.map (moveLabel 1))).1
          (dualRowObj cr V (r.map (moveLabel 1)))
          (rowMap (Crossing.structure' hγ.anchor cr) (r.map (moveLabel 1)) fun _ => q).f := by
    have h := congrArg (·.f) (movedHom_rowMap (Crossing.structure' hγ.anchor cr) 1 f
      (fun _ => q) fun _ => p)
    rw [← rightMate_comp, ← rightMate_comp, Category.assoc]
    exact congrArg (rightMate
      (rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) (r.map (moveLabel 1))).1 _
      (rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) (r'.map (moveLabel 1))).1 _)
      h.symm
  rw [segPairing, segWeight]
  simp only [hm]
  let _ := P t
  let _ := P v
  exact trace_of_mates (cellsVector_comp hγ cr P p Y hY t _ v l)
    (comp_cellsCovector hγ cr P q X hX t _ v l')

end FurtherTheorems.GraphHQFT

end
