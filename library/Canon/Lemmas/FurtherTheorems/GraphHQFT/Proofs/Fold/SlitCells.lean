/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SlitMates
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.SplitAverage
import Canon.Lemmas.StateSum.TriangleMate

/-!
# The cells of a slit

At a coupon a strand is surrounded by the four triangles of a cell. The vector or covector of the
cell, composed with a crossed morphism to or from the colour of the slit, is that of two triangles
behind and two in front of the strand, with a vector or covector at the middle of the arc.

## Main definitions

* `FurtherTheorems.GraphHQFT.slitCovector`, `FurtherTheorems.GraphHQFT.slitVector`: the covector and the
  vector at the middle of an arc.
* `FurtherTheorems.GraphHQFT.dualPass`, `FurtherTheorems.GraphHQFT.dualPassBack`: the dual of a colour
  passes a triangle.

## Main results

* `FurtherTheorems.GraphHQFT.comp_cellCovector`, `FurtherTheorems.GraphHQFT.cellVector_comp`: the cells.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple FieldTheoryResults.CouponRows FieldTheoryResults.SurgeryHQFT
open FurtherProofs.HQFTComparison
open CategoryTheory.PivotalCategoryB (scalarDim leftDualPairing)
open _root_.StateSum (traceDualOfIso cutObj)
open _root_.StateSum.Graded (labelDeg isLabelFamily_label)

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

attribute [local instance] leftDualPairing summandPairing

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {γ : Grading G C}
  (R : Reps k γ) {E : Finset G}

section Bend

variable (j : R.FinLabel E) {P Q : C}

theorem finTraceDual_symm_bendR (f : P ⟶ Q ⊗ finObj R j) : (R.finTraceDual j).symm.bendR f =
    f ▷ (finObj R j)ᘁ ≫ (α_ _ _ _).hom ≫ Q ◁ ε_ (finObj R j)ᘁ (finObj R j) ≫ (ρ_ Q).hom := by
  have h : (R.finTraceDual j).symm.ε = ε_ (finObj R j)ᘁ (finObj R j) := by
    change _ ◁ (𝟙 _) ≫ _ = _
    simp
  rw [_root_.StateSum.TraceDual.bendR, h]

theorem finTraceDual_symm_bendL (f : P ⟶ finObj R j ⊗ Q) : (R.finTraceDual j).symm.bendL f =
    (finObj R j)ᘁ ◁ f ≫ (α_ _ _ _).inv ≫ ε_ (finObj R j) (finObj R j)ᘁ ▷ Q ≫ (λ_ Q).hom := by
  have h : (R.finTraceDual j).symm.ε' = ε_ (finObj R j) (finObj R j)ᘁ := by
    change (𝟙 _) ▷ _ ≫ _ = _
    simp
  rw [_root_.StateSum.TraceDual.bendL, h]

theorem finTraceDual_symm_unbendR (f : Q ⊗ finObj R j ⟶ P) : (R.finTraceDual j).symm.unbendR f =
    (ρ_ Q).inv ≫ Q ◁ η_ (finObj R j) (finObj R j)ᘁ ≫ (α_ _ _ _).inv ≫ f ▷ (finObj R j)ᘁ := by
  have h : (R.finTraceDual j).symm.η' = η_ (finObj R j) (finObj R j)ᘁ := by
    change _ ≫ _ ◁ (𝟙 _) = _
    simp
  rw [_root_.StateSum.TraceDual.unbendR, h]

theorem finTraceDual_symm_unbendL (f : finObj R j ⊗ Q ⟶ P) : (R.finTraceDual j).symm.unbendL f =
    (λ_ Q).inv ≫ η_ (finObj R j)ᘁ (finObj R j) ▷ Q ≫ (α_ _ _ _).hom ≫ (finObj R j)ᘁ ◁ f := by
  have h : (R.finTraceDual j).symm.η = η_ (finObj R j)ᘁ (finObj R j) := by
    change _ ≫ (𝟙 _) ▷ _ = _
    simp
  rw [_root_.StateSum.TraceDual.unbendL, h]

end Bend

/-- The vectors of the triangles with labels of finitely many degrees. -/
abbrev finB (a b c : R.FinLabel E) (i : ℕ) : finObj R b ⟶ finObj R a ⊗ finObj R c :=
  R.B (R.incl E a) (R.incl E b) (R.incl E c) i

/-- The covectors of the triangles with labels of finitely many degrees. -/
abbrev finB' (a b c : R.FinLabel E) (i : ℕ) : finObj R a ⊗ finObj R c ⟶ finObj R b :=
  R.B' (R.incl E a) (R.incl E b) (R.incl E c) i

section Pass

variable (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) (g : G) (V : γ.GCentre) (N N₁ : C)
  [ExactPairing (cr g V).pt.1 N] [ExactPairing V.1 N₁] (j : R.FinLabel E)

/-- The dual of a colour passes the object of a label. -/
def dualPass (hj : γ.component g (finObj R j)ᘁ) : finObj R j ⊗ N ⟶ N₁ ⊗ finObj R j :=
  rightMate ((finObj R j)ᘁ ⊗ V.1) (N₁ ⊗ finObj R j) ((cr g V).pt.1 ⊗ (finObj R j)ᘁ) (finObj R j ⊗ N)
    ((cr g V).e _ hj).hom

/-- The dual of a colour passes the object of a label the other way. -/
def dualPassBack (hj : γ.component g (finObj R j)ᘁ) : N₁ ⊗ finObj R j ⟶ finObj R j ⊗ N :=
  rightMate ((cr g V).pt.1 ⊗ (finObj R j)ᘁ) (finObj R j ⊗ N) ((finObj R j)ᘁ ⊗ V.1) (N₁ ⊗ finObj R j)
    ((cr g V).e _ hj).inv

end Pass

variable [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (hγ : γ.IsGFusion k) {V : γ.GCentre}

section Slit

variable (h l : R.Label)

/-- The pairing of the object of a slit with that of the slit read backwards. -/
@[instance_reducible]
def slitPairing : ExactPairing (R.obj l ⊗ ((R.obj h)ᘁ : C)) (R.obj h ⊗ ((R.obj l)ᘁ : C)) :=
  letI := (traceDualOfIso k (Iso.refl ((R.obj l)ᘁ : C))).exactPairing
  letI := (traceDualOfIso k (Iso.refl ((R.obj h)ᘁ : C))).symm.exactPairing
  inferInstance

/-- The weighted pairing of the induced objects. -/
@[instance_reducible]
def indSlitPairing : ExactPairing (indObj (R.S 1) (duals (R.S 1)) (R.obj l ⊗ ((R.obj h)ᘁ : C)))
    (indObj (R.S 1) (duals (R.S 1)) (R.obj h ⊗ ((R.obj l)ᘁ : C))) :=
  letI := slitPairing R h l
  biprodPairing (summand (R.S 1) (duals (R.S 1)) (R.obj l ⊗ ((R.obj h)ᘁ : C)))
    (summand (R.S 1) (duals (R.S 1)) (R.obj h ⊗ ((R.obj l)ᘁ : C)))
    (fun i => (scalarDim k (R.S 1 i))⁻¹) fun i => inv_ne_zero (scalarDim_reps_ne_zero hγ R 1 i)

variable {h l}

/-- The covector at the middle of an arc that a morphism from the colour of a slit gives. -/
def slitCovector (q : slitObj R h l ⟶ V) (N₁ : C) [ExactPairing V.1 N₁] :
    N₁ ⊗ R.obj l ⟶ R.obj h :=
  letI := slitPairing R h l
  rightMate (R.obj l ⊗ ((R.obj h)ᘁ : C)) (R.obj h ⊗ ((R.obj l)ᘁ : C)) V.1 N₁
    (indUnit (R.isRepresentative 1) _ ≫ q.f) ▷ R.obj l ≫ (α_ _ _ _).hom ≫
      R.obj h ◁ ε_ (R.obj l) ((R.obj l)ᘁ : C) ≫ (ρ_ _).hom

/-- The vector at the middle of an arc that a morphism to the colour of a slit gives. -/
def slitVector (p : V ⟶ slitObj R h l) (N₁ : C) [ExactPairing V.1 N₁] :
    R.obj h ⟶ N₁ ⊗ R.obj l :=
  letI := indSlitPairing R hγ h l
  (ρ_ _).inv ≫ R.obj h ◁ η_ ((R.obj l)ᘁ : C) (R.obj l) ≫ (α_ _ _ _).inv ≫
    (indUnit (R.isRepresentative 1) (R.obj h ⊗ ((R.obj l)ᘁ : C)) ≫
      rightMate V.1 N₁ (indObj (R.S 1) (duals (R.S 1)) (R.obj l ⊗ ((R.obj h)ᘁ : C)))
        (indObj (R.S 1) (duals (R.S 1)) (R.obj h ⊗ ((R.obj l)ᘁ : C))) p.f) ▷ R.obj l

end Slit

section Cell

variable {ι : Type} {hi lo : ι → R.FinLabel E} {g : G} {a : ι}

/-- The covector at the middle of an arc, for labels of finitely many degrees. -/
abbrev finSlitCovector (q : finSlit R E hi lo a ⟶ V) (N₁ : C) [ExactPairing V.1 N₁] :
    N₁ ⊗ finObj R (lo a) ⟶ finObj R (hi a) :=
  slitCovector R (h := R.incl E (hi a)) (l := R.incl E (lo a)) q N₁

/-- The vector at the middle of an arc, for labels of finitely many degrees. -/
abbrev finSlitVector (p : V ⟶ finSlit R E hi lo a) (N₁ : C) [ExactPairing V.1 N₁] :
    finObj R (hi a) ⟶ N₁ ⊗ finObj R (lo a) :=
  slitVector R hγ (h := R.incl E (hi a)) (l := R.incl E (lo a)) p N₁

variable (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A)

open scoped Classical in
/-- **The covector of a cell**, after a crossed morphism from the colour of its slit. -/
theorem comp_cellCovector {q : finSlit R E hi lo a ⟶ V}
    {h : (cr g (finSlit R E hi lo a)).pt ⟶ (cr g V).pt}
    (H : (cr g (finSlit R E hi lo a)).IsOver (cr g V) q h) (N N₁ : C)
    [ExactPairing (cr g V).pt.1 N] [ExactPairing V.1 N₁] (v : R.FinLabel E)
    (y : Cell (R.FinLabel E) ℕ) (e : y.cut.1.1 = g⁻¹)
    (hj : γ.component g (finObj R y.cut)ᘁ) :
    letI := finStrandPairing R hi lo hγ cr (g, a)
    finObj R y.side ◁ rightMate (cr g (finSlit R E hi lo a)).pt.1
          (cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualSlit hi lo (g, a)))
          (cr g V).pt.1 N h.f ≫
        cellCovector (finObj R) (fun j => (finObj R j)ᘁ) (fun j => R.finTraceDual j) (finB R)
          (finB' R) R.isRepresentative (deg := labelDeg E)
          (isLabelFamily_label R.isRepresentative E).mem (dualSlit hi lo (g, a)) v y =
      scalarDim k (finObj R y.cut) •
        (finB R y.upRight y.side y.cut (y.state 3) ▷ N ≫ (α_ _ _ _).hom ≫
          finObj R y.upRight ◁ (dualPass R cr g V N N₁ y.cut hj ≫
            N₁ ◁ finB R (lo a) y.cut y.downLeft (y.state 2) ≫ (α_ _ _ _).inv ≫
            finSlitCovector R q N₁ ▷ finObj R y.downLeft) ≫ (α_ _ _ _).inv ≫
          finB' R y.upRight y.upLeft (hi a) (y.state 1) ▷ finObj R y.downLeft ≫
          finB' R y.upLeft v y.downLeft (y.state 0)) := by
  let _ := colourPairing (fun j => R.finTraceDual (F := E) j) hi lo a
  let _ := finStrandPairing R hi lo hγ cr (g, a)
  have h₁ := rightMate_comp_cutPi R hγ cr H N N₁ y.cut e hj
  rw [cellCovector, _root_.StateSum.covec102_eq, _root_.StateSum.covec012_eq,
    _root_.StateSum.covec021_eq, _root_.StateSum.covec012_eq, finTraceDual_symm_bendR,
    finTraceDual_symm_bendL]
  refine Eq.trans ?_ (congrArg (_ • ·) ((cell_covector_aux (finObj R y.cut)ᘁ
    (finB R y.upRight y.side y.cut (y.state 3)) (finB R (lo a) y.cut y.downLeft (y.state 2))
    (finB' R y.upRight y.upLeft (hi a) (y.state 1)) (finB' R y.upLeft v y.downLeft (y.state 0))
    (dualPass R cr g V N N₁ y.cut hj) (rightMate (finColour R hi lo a) (finObj R (hi a) ⊗
      (finObj R (lo a))ᘁ) V.1 N₁ (indUnit (R.isRepresentative 1) _ ≫ q.f))
    (ε_ (finObj R (lo a)) (finObj R (lo a))ᘁ)).trans ?_))
  · have key : ∀ {s A B D T : C} (m : A ⟶ B) (p : B ⟶ D) (x : s ⊗ D ⟶ T) (c : k) (z : A ⟶ D),
        m ≫ p = c • z → s ◁ m ≫ s ◁ p ≫ x = c • (s ◁ z ≫ x) := by
      intro s A B D T m p x c z hm
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, hm, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp]
    exact key _ _ _ _ _ h₁
  · have hq : finSlitCovector R q N₁ =
        rightMate (finColour R hi lo a) (finObj R (hi a) ⊗ (finObj R (lo a))ᘁ) V.1 N₁
          (indUnit (R.isRepresentative 1) _ ≫ q.f) ▷ finObj R (lo a) ≫ (α_ _ _ _).hom ≫
            finObj R (hi a) ◁ ε_ (finObj R (lo a)) (finObj R (lo a))ᘁ ≫ (ρ_ _).hom := rfl
    simp [monoidalComp, hq]

open scoped Classical in
/-- **The vector of a cell**, before a crossed morphism to the colour of its slit. -/
theorem cellVector_comp {p : V ⟶ finSlit R E hi lo a}
    {h : (cr g V).pt ⟶ (cr g (finSlit R E hi lo a)).pt}
    (H : (cr g V).IsOver (cr g (finSlit R E hi lo a)) p h) (N N₁ : C)
    [ExactPairing (cr g V).pt.1 N] [ExactPairing V.1 N₁] (v : R.FinLabel E)
    (y : Cell (R.FinLabel E) ℕ) (e : y.cut.1.1 = g⁻¹)
    (hj : γ.component g (finObj R y.cut)ᘁ) :
    letI := finStrandPairing R hi lo hγ cr (g, a)
    cellVector (finObj R) (fun j => (finObj R j)ᘁ) (fun j => R.finTraceDual j) (finB R) (finB' R)
          R.isRepresentative (deg := labelDeg E) (isLabelFamily_label R.isRepresentative E).mem
          (dualSlit hi lo (g, a)) v y ≫
        finObj R y.side ◁ rightMate (cr g V).pt.1 N (cr g (finSlit R E hi lo a)).pt.1
          (cutObj (finObj R) (fun j => (finObj R j)ᘁ) R.S (dualSlit hi lo (g, a))) h.f =
      finB R y.upLeft v y.downLeft (y.state 0) ≫
        finB R y.upRight y.upLeft (hi a) (y.state 1) ▷ finObj R y.downLeft ≫ (α_ _ _ _).hom ≫
        finObj R y.upRight ◁ (finSlitVector R hγ p N₁ ▷ finObj R y.downLeft ≫ (α_ _ _ _).hom ≫
          N₁ ◁ finB' R (lo a) y.cut y.downLeft (y.state 2) ≫
          dualPassBack R cr g V N N₁ y.cut hj) ≫ (α_ _ _ _).inv ≫
        finB' R y.upRight y.side y.cut (y.state 3) ▷ N := by
  let _ := finStrandPairing R hi lo hγ cr (g, a)
  let _ := finInducedPairing R hi lo hγ 1 a
  have h₁ := cutIota_comp_rightMate R hγ cr H N N₁ y.cut e hj
  rw [cellVector, _root_.StateSum.vec102_eq, _root_.StateSum.vec012_eq,
    _root_.StateSum.vec021_eq, _root_.StateSum.vec012_eq, finTraceDual_symm_unbendR,
    finTraceDual_symm_unbendL]
  refine Eq.trans ?_ ((cell_vector_aux (finObj R y.cut)ᘁ
    (finB R y.upLeft v y.downLeft (y.state 0)) (finB R y.upRight y.upLeft (hi a) (y.state 1))
    (finB' R (lo a) y.cut y.downLeft (y.state 2)) (finB' R y.upRight y.side y.cut (y.state 3))
    (indUnit (R.isRepresentative 1) (finObj R (hi a) ⊗ (finObj R (lo a))ᘁ) ≫
      rightMate V.1 N₁ (indObj (R.S 1) (duals (R.S 1)) (finColour R hi lo a))
        (indObj (R.S 1) (duals (R.S 1)) (finObj R (hi a) ⊗ (finObj R (lo a))ᘁ)) p.f)
    (dualPassBack R cr g V N N₁ y.cut hj) (η_ (finObj R (lo a))ᘁ (finObj R (lo a)))).trans ?_)
  · have key : ∀ {s A B D T T' : C} (f : T ⟶ T') (i : T' ⟶ s ⊗ A) (m : A ⟶ B) (p : B ⟶ D)
        (z : A ⟶ D), m ≫ p = z → (f ≫ i ≫ 𝟙 _ ≫ s ◁ m) ≫ s ◁ p = (f ≫ i ≫ 𝟙 _) ≫ s ◁ z := by
      rintro s A B D T T' f i m p _ rfl
      simp
    exact key _ _ _ _ _ h₁
  · have hp : finSlitVector R hγ p N₁ =
        (ρ_ _).inv ≫ finObj R (hi a) ◁ η_ (finObj R (lo a))ᘁ (finObj R (lo a)) ≫ (α_ _ _ _).inv ≫
          (indUnit (R.isRepresentative 1) (finObj R (hi a) ⊗ (finObj R (lo a))ᘁ) ≫
            rightMate V.1 N₁ (indObj (R.S 1) (duals (R.S 1)) (finColour R hi lo a))
              (indObj (R.S 1) (duals (R.S 1)) (finObj R (hi a) ⊗ (finObj R (lo a))ᘁ)) p.f) ▷
                finObj R (lo a) :=
      rfl
    simp [hp]

end Cell

end FurtherTheorems.GraphHQFT

end
