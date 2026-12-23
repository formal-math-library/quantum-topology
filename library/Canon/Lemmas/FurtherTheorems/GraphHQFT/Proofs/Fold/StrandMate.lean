/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.RowPairing
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.StrandVector

/-!
# The strands of dual labels

The vectors and covectors of the cells at a coupon are the mates of those of its strands, for the
dual labels.

## Main results

* `FurtherTheorems.GraphHQFT.comp_cellCovector_eq`, `FurtherTheorems.GraphHQFT.cellVector_comp_eq`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT CenterInduction Pivotal
open FieldTheoryResults.CouponRows FieldTheoryResults.SurgeryHQFT FurtherProofs.HQFTComparison
open CategoryTheory.PivotalCategoryB (scalarDim leftDualPairing)
open _root_.StateSum (cutIota cutObj)
open _root_.StateSum.Graded (labelDeg isLabelFamily_label)

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} {E : Finset G} (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)

variable {T : R.FinLabel E → C}

section Pass

variable (P : ∀ j, ExactPairing (T j) (finObj R j)) {g : G} {A : γ.GCentre} (N N₁ : C)
  [ExactPairing (cr g A).pt.1 N] [ExactPairing A.1 N₁] (j : R.FinLabel E)
  (hj : γ.component g ((finObj R j)ᘁ : C)) (hj' : γ.component g (T j))

/-- The dual of a colour passes the object of a label. -/
theorem dualPass_eq : letI := P j
    rightMate (T j ⊗ A.1) (N₁ ⊗ finObj R j) ((cr g A).pt.1 ⊗ T j) (finObj R j ⊗ N)
      ((cr g A).e (T j) hj').hom = dualPass R cr g A N N₁ j hj := by
  let _ := P j
  obtain ⟨θ, hθ⟩ := exists_rightMate_eq_id (T j) ((finObj R j)ᘁ : C) (finObj R j)
  have h := congrArg (rightMate (T j ⊗ A.1) (N₁ ⊗ finObj R j)
    ((cr g A).pt.1 ⊗ ((finObj R j)ᘁ : C)) (finObj R j ⊗ N)) ((cr g A).natural hj' hj θ)
  rw [rightMate_comp (Y' := N₁ ⊗ finObj R j), rightMate_comp (Y' := finObj R j ⊗ N),
    rightMate_whiskerRight, rightMate_whiskerLeft, hθ, MonoidalCategory.whiskerLeft_id,
    id_whiskerRight, Category.comp_id, Category.id_comp] at h
  exact h.symm

theorem dualPassBack_eq : letI := P j
    rightMate ((cr g A).pt.1 ⊗ T j) (finObj R j ⊗ N) (T j ⊗ A.1) (N₁ ⊗ finObj R j)
      ((cr g A).e (T j) hj').inv = dualPassBack R cr g A N N₁ j hj := by
  let _ := P j
  obtain ⟨θ, hθ⟩ := exists_rightMate_eq_id (T j) ((finObj R j)ᘁ : C) (finObj R j)
  have h := congrArg (rightMate ((cr g A).pt.1 ⊗ T j) (finObj R j ⊗ N)
    (((finObj R j)ᘁ : C) ⊗ A.1) (N₁ ⊗ finObj R j)) ((cr g A).inv_natural hj' hj θ)
  rw [rightMate_comp (Y' := finObj R j ⊗ N), rightMate_comp (Y' := N₁ ⊗ finObj R j),
    rightMate_whiskerRight, rightMate_whiskerLeft, hθ, MonoidalCategory.whiskerLeft_id,
    id_whiskerRight, Category.comp_id, Category.id_comp] at h
  exact h.symm

end Pass

variable [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)] {ι : Type}
  {hi lo : ι → R.FinLabel E} (hγ : γ.IsGFusion k) {V : ι → γ.GCentre}
  {P : ∀ j, ExactPairing (T j) (finObj R j)}
  (hT : ∀ j g, γ.component g (T j) ↔ j.1.1 = g⁻¹)
  {B : ∀ a b c : R.FinLabel E, ℕ → (T b ⟶ T a ⊗ T c)}
  {B' : ∀ a b c : R.FinLabel E, ℕ → (T a ⊗ T c ⟶ T b)}
  (hB : ∀ a b c i, letI := P a; letI := P b; letI := P c
    rightMate (T b) (finObj R b) (T c ⊗ T a) (finObj R a ⊗ finObj R c) (B c b a i) =
      finB' R a b c i)
  (hB' : ∀ a b c i, letI := P a; letI := P b; letI := P c
    rightMate (T c ⊗ T a) (finObj R a ⊗ finObj R c) (T b) (finObj R b) (B' c b a i) =
      finB R a b c i)

include hT hB hB'

open scoped Classical in
/-- The covector of a cell after a moved morphism from the colour of a slit is the mate of the
vector of the strand. -/
theorem comp_cellCovector_eq {q : ∀ a, finSlit R E hi lo a ⟶ V a}
    {y : ∀ a, T (hi a) ⟶ T (lo a) ⊗ (V a).1}
    (hy : ∀ a, letI := P (hi a); letI := P (lo a)
      rightMate (T (hi a)) (finObj R (hi a)) (T (lo a) ⊗ (V a).1)
        (((V a).1ᘁ : C) ⊗ finObj R (lo a)) (y a) = finSlitCovector R (q a) ((V a).1ᘁ : C))
    (s : G × ι) (v : R.FinLabel E) (z : Cell (R.FinLabel E) ℕ) :
    letI := finStrandPairing R hi lo hγ cr s; letI := P v; letI := P z.side
      finObj R z.side ◁ rightMate (cr s.1 (finSlit R E hi lo s.2)).pt.1
          (cutObj (finObj R) (fun j => ((finObj R j)ᘁ : C)) R.S (dualSlit hi lo s))
          (strandObj cr V s) ((strandObj cr V s)ᘁ : C)
          (((Crossing.structure' hγ.anchor cr).action.F s.1).map (q s.2)).f ≫
        cellCovector (finObj R) (fun j => ((finObj R j)ᘁ : C)) (fun j => R.finTraceDual j)
          (finB R) (finB' R) R.isRepresentative (deg := labelDeg E)
          (isLabelFamily_label R.isRepresentative E).mem
          (dualSlit hi lo s) v z =
      scalarDim k (finObj R z.cut) • rightMate (T v) (finObj R v) (strandObj cr V s ⊗ T z.side)
        (finObj R z.side ⊗ ((strandObj cr V s)ᘁ : C)) (strandVector cr B B' y s v z) := by
  let _ := P v
  let _ := P z.side
  by_cases h : γ.component s.1 (T z.cut)
  · have e := (hT z.cut s.1).1 h
    have hj : γ.component s.1 ((finObj R z.cut)ᘁ : C) := (γ.isClosedUnderIsomorphisms s.1).of_iso
      (leftDualIso (P z.cut) (leftDualPairing (finObj R z.cut))) h
    have h₁ := comp_cellCovector R hγ cr (Crossing.isOver_map hγ.anchor cr s.1 (q s.2))
      ((strandObj cr V s)ᘁ : C) ((V s.2).1ᘁ : C) v z e hj
    refine h₁.trans (congrArg (_ • ·) ?_)
    rw [strandVector, dif_pos h]
    let _ := P z.upLeft
    let _ := P z.downLeft
    let _ := P z.upRight
    let _ := P z.cut
    let _ := P (hi s.2)
    let _ := P (lo s.2)
    refine Eq.trans ?_ (rightMate_throughCell (v' := finObj R v) (A' := finObj R z.downLeft)
      (d' := finObj R z.upLeft) (h' := finObj R (hi s.2)) (B' := finObj R z.upRight)
      (l' := finObj R (lo s.2)) (c' := finObj R z.cut) (s' := finObj R z.side)
      (V' := ((V s.2).1ᘁ : C)) (U' := ((strandObj cr V s)ᘁ : C)) _ _ _ _ _ _).symm
    have hx := dualPass_eq cr P (g := s.1) (A := V s.2) ((strandObj cr V s)ᘁ : C)
      ((V s.2).1ᘁ : C) z.cut hj h
    rw [hB, hB, hB', hB', hy]
    exact congrArg (fun f => _ ≫ _ ≫ _ ◁ (f ≫ _) ≫ _) hx.symm
  · have h₀ : cutPi (finObj R) (fun j => ((finObj R j)ᘁ : C)) (fun j => R.finTraceDual j)
        R.isRepresentative (deg := labelDeg E)
        (isLabelFamily_label R.isRepresentative E).mem
        (dualSlit hi lo s) z.cut = 0 := by
      rw [cutPi]
      split_ifs with h₁ h₂
      · exact absurd ((hT z.cut s.1).2 h₂) h
      · rfl
      · rfl
    rw [cellCovector, h₀, strandVector, dif_neg h]
    have h₁ : rightMate (T v) (finObj R v) (strandObj cr V s ⊗ T z.side)
        (finObj R z.side ⊗ ((strandObj cr V s)ᘁ : C)) 0 = 0 := rightMate_zero
    rw [h₁]
    simp [monoidalComp]

open scoped Classical in
/-- The vector of a cell before a moved morphism to the colour of a slit is the mate of the covector
of the strand. -/
theorem cellVector_comp_eq {p : ∀ a, V a ⟶ finSlit R E hi lo a}
    {y : ∀ a, T (lo a) ⊗ (V a).1 ⟶ T (hi a)}
    (hy : ∀ a, letI := P (hi a); letI := P (lo a)
      rightMate (T (lo a) ⊗ (V a).1) (((V a).1ᘁ : C) ⊗ finObj R (lo a)) (T (hi a))
        (finObj R (hi a)) (y a) = finSlitVector R hγ (p a) ((V a).1ᘁ : C))
    (s : G × ι) (v : R.FinLabel E) (z : Cell (R.FinLabel E) ℕ) :
    letI := finStrandPairing R hi lo hγ cr s; letI := P v; letI := P z.side
      cellVector (finObj R) (fun j => ((finObj R j)ᘁ : C)) (fun j => R.finTraceDual j)
          (finB R) (finB' R) R.isRepresentative (deg := labelDeg E)
          (isLabelFamily_label R.isRepresentative E).mem
          (dualSlit hi lo s) v z ≫
        finObj R z.side ◁ rightMate (strandObj cr V s) ((strandObj cr V s)ᘁ : C)
          (cr s.1 (finSlit R E hi lo s.2)).pt.1
          (cutObj (finObj R) (fun j => ((finObj R j)ᘁ : C)) R.S (dualSlit hi lo s))
          (((Crossing.structure' hγ.anchor cr).action.F s.1).map (p s.2)).f =
      rightMate (strandObj cr V s ⊗ T z.side) (finObj R z.side ⊗ ((strandObj cr V s)ᘁ : C)) (T v)
        (finObj R v) (strandCovector cr B B' y s v z) := by
  let _ := P v
  let _ := P z.side
  by_cases h : γ.component s.1 (T z.cut)
  · have e := (hT z.cut s.1).1 h
    have hj : γ.component s.1 ((finObj R z.cut)ᘁ : C) := (γ.isClosedUnderIsomorphisms s.1).of_iso
      (leftDualIso (P z.cut) (leftDualPairing (finObj R z.cut))) h
    have h₁ := cellVector_comp R hγ cr (Crossing.isOver_map hγ.anchor cr s.1 (p s.2))
      ((strandObj cr V s)ᘁ : C) ((V s.2).1ᘁ : C) v z e hj
    refine h₁.trans ?_
    rw [strandCovector, dif_pos h]
    let _ := P z.upLeft
    let _ := P z.downLeft
    let _ := P z.upRight
    let _ := P z.cut
    let _ := P (hi s.2)
    let _ := P (lo s.2)
    refine Eq.trans ?_ (rightMate_backThroughCell (v' := finObj R v) (A' := finObj R z.downLeft)
      (d' := finObj R z.upLeft) (h' := finObj R (hi s.2)) (B' := finObj R z.upRight)
      (l' := finObj R (lo s.2)) (c' := finObj R z.cut) (s' := finObj R z.side)
      (V' := ((V s.2).1ᘁ : C)) (U' := ((strandObj cr V s)ᘁ : C)) _ _ _ _ _ _).symm
    have hx := dualPassBack_eq cr P (g := s.1) (A := V s.2) ((strandObj cr V s)ᘁ : C)
      ((V s.2).1ᘁ : C) z.cut hj h
    rw [hB, hB, hB', hB', hy]
    exact congrArg (fun f => _ ≫ _ ≫ _ ≫ _ ◁ (_ ≫ _ ≫ _ ≫ f) ≫ _) hx.symm
  · have h₀ : cutIota (finObj R) (fun j => ((finObj R j)ᘁ : C)) (fun j => R.finTraceDual j)
        R.isRepresentative (deg := labelDeg E)
        (isLabelFamily_label R.isRepresentative E).mem
        (dualSlit hi lo s) z.cut = 0 := by
      rw [cutIota]
      split_ifs with h₁
      · exact absurd ((hT z.cut s.1).2 h₁) h
      · rfl
    rw [cellVector, h₀, strandCovector, dif_neg h]
    have h₁ : rightMate (strandObj cr V s ⊗ T z.side) (finObj R z.side ⊗ ((strandObj cr V s)ᘁ : C))
        (T v) (finObj R v) 0 = 0 := rightMate_zero
    rw [h₁]
    simp [monoidalComp]

end FurtherTheorems.GraphHQFT

end
