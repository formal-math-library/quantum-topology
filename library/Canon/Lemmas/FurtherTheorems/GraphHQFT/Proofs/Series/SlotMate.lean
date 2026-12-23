/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Rim.WeightImage
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Place
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Series.SlotCells

/-!
# The mate of a morphism at one strand

The mate of a morphism of rows acts on the slits.  For a morphism at one strand it is a morphism at
one slit.

## Main results

* `FurtherTheorems.GraphHQFT.rowMate_comp`: the mate of a composite.
* `FurtherTheorems.GraphHQFT.rowMate_placeHom`: the mate of a morphism at one strand.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open DefectTQFT DefectTQFT.TetraSystem

universe w w' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

open FieldTheoryResults.SurgeryHQFT FieldTheoryResults.CouponRows FurtherProofs.HQFTComparison
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre DefectTQFT.SurgeryHQFT
open CenterInduction Pivotal CategoryTheory.Semisimple
open _root_.StateSum (slotsObj cutObj scalarTraceForm)

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C]

section Move

variable (Z : BraidedGCrossed k G C) {ι : Type} (V : ι → C) (g : G)

/-- A morphism of rows next to a strand, moved. -/
theorem rowMoveIso_whiskerLeft (a : G × ι) {r r' : List (G × ι)}
    (f : rowObj Z V r ⟶ rowObj Z V r') :
    (rowMoveIso Z V g (a :: r)).hom ≫ (Z.action.F g).map ((Z.action.F a.1).obj (V a.2) ◁ f) ≫
        (rowMoveIso Z V g (a :: r')).inv =
      (Z.action.F (g * a.1)).obj (V a.2) ◁
        ((rowMoveIso Z V g r).hom ≫ (Z.action.F g).map f ≫ (rowMoveIso Z V g r').inv) := by
  have key : ∀ {A A' B B' D D' : C} (i : A' ≅ (Z.action.F g).obj A) (m : B' ≅ (Z.action.F g).obj B)
      (m' : D' ≅ (Z.action.F g).obj D) (f : B ⟶ D),
      (tensorIso i m ≪≫ Functor.Monoidal.μIso (Z.action.F g) A B).hom ≫
          (Z.action.F g).map (A ◁ f) ≫
          (tensorIso i m' ≪≫ Functor.Monoidal.μIso (Z.action.F g) A D).inv =
        A' ◁ (m.hom ≫ (Z.action.F g).map f ≫ m'.inv) := fun i m m' f => by
    simp [MonoidalCategory.tensorHom_def, ← Functor.LaxMonoidal.μ_natural_right_assoc,
      whisker_exchange_assoc]
  exact key _ _ _ _

/-- A morphism of a strand next to a row, moved. -/
theorem rowMoveIso_whiskerRight {x y : G × ι}
    (h : (Z.action.F x.1).obj (V x.2) ⟶ (Z.action.F y.1).obj (V y.2)) (r : List (G × ι)) :
    (rowMoveIso Z V g (x :: r)).hom ≫ (Z.action.F g).map (h ▷ rowObj Z V r) ≫
        (rowMoveIso Z V g (y :: r)).inv =
      ((Z.action.γ g x.1).inv.app (V x.2) ≫ (Z.action.F g).map h ≫
        (Z.action.γ g y.1).hom.app (V y.2)) ▷ rowObj Z V (r.map (moveLabel g)) := by
  have key : ∀ {A A' B B' D D' : C} (i : A' ≅ (Z.action.F g).obj A) (m : B' ≅ (Z.action.F g).obj B)
      (i' : D' ≅ (Z.action.F g).obj D) (f : A ⟶ D),
      (tensorIso i m ≪≫ Functor.Monoidal.μIso (Z.action.F g) A B).hom ≫
          (Z.action.F g).map (f ▷ B) ≫
          (tensorIso i' m ≪≫ Functor.Monoidal.μIso (Z.action.F g) D B).inv =
        (i.hom ≫ (Z.action.F g).map f ≫ i'.inv) ▷ B' := fun i m i' f => by
    simp [MonoidalCategory.tensorHom_def, ← Functor.LaxMonoidal.μ_natural_left_assoc,
      whisker_exchange_assoc]
  exact key _ _ _ _

end Move

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} (hγ : γ.IsGFusion k) (R : Reps k γ)
  [IsIdempotentComplete C]
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A) (E : Finset G) {ι : Type}
  (hi lo : ι → R.FinLabel E)

/-- **The mate of a composite of morphisms of rows.** -/
theorem rowMate_comp {r r' r'' : List (G × ι)}
    (f : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r')
    (g : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r' ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r'') :
    rowMate hγ R cr E hi lo r r'' (f ≫ g) =
      rowMate hγ R cr E hi lo r' r'' g ≫ rowMate hγ R cr E hi lo r r' f := by
  let Z := Crossing.structure' hγ.anchor cr
  let V := finSlit R E hi lo
  let _ := finRowPairing hγ R cr E hi lo (r.map (moveLabel 1))
  let _ := finRowPairing hγ R cr E hi lo (r'.map (moveLabel 1))
  let _ := finRowPairing hγ R cr E hi lo (r''.map (moveLabel 1))
  have h : (rowMoveIso Z V 1 r).hom ≫ (Z.action.F 1).map (f ≫ g) ≫ (rowMoveIso Z V 1 r'').inv =
      ((rowMoveIso Z V 1 r).hom ≫ (Z.action.F 1).map f ≫ (rowMoveIso Z V 1 r').inv) ≫
        (rowMoveIso Z V 1 r').hom ≫ (Z.action.F 1).map g ≫ (rowMoveIso Z V 1 r'').inv := by
    simp
  refine (congrArg (fun m : rowObj Z V (r.map (moveLabel 1)) ⟶ rowObj Z V (r''.map (moveLabel 1)) =>
    rightMate (rowObj Z V (r.map (moveLabel 1))).1 _ (rowObj Z V (r''.map (moveLabel 1))).1 _ m.f)
    h).trans ?_
  exact rightMate_comp (Y' := slotsObj _ _ R.S (dualRow hi lo (r'.map (moveLabel 1))) (𝟙_ C)) _ _

/-- The mate of a morphism of rows next to a strand. -/
theorem rowMate_whiskerLeft (a : G × ι) {r r' : List (G × ι)}
    (f : rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r ⟶
      rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r') :
    rowMate hγ R cr E hi lo (a :: r) (a :: r')
        (((Crossing.structure' hγ.anchor cr).action.F a.1).obj (finSlit R E hi lo a.2) ◁ f) =
      rowMate hγ R cr E hi lo r r' f ▷ cutObj (_root_.StateSum.Graded.label R.S E)
        (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S
          (dualSlit hi lo (moveLabel 1 a)) := by
  let Z := Crossing.structure' hγ.anchor cr
  let V := finSlit R E hi lo
  let _ := finRowPairing hγ R cr E hi lo (r.map (moveLabel 1))
  let _ := finRowPairing hγ R cr E hi lo (r'.map (moveLabel 1))
  let _ := strandPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j) hi lo
    (scalarDim_reps_ne_zero hγ R) (moveLabel 1 a)
  let _ := finRowPairing hγ R cr E hi lo ((a :: r).map (moveLabel 1))
  let _ := finRowPairing hγ R cr E hi lo ((a :: r').map (moveLabel 1))
  refine (congrArg (fun m : rowObj Z V ((a :: r).map (moveLabel 1)) ⟶
      rowObj Z V ((a :: r').map (moveLabel 1)) =>
    rightMate (rowObj Z V ((a :: r).map (moveLabel 1))).1 _
      (rowObj Z V ((a :: r').map (moveLabel 1))).1 _ m.f)
    (rowMoveIso_whiskerLeft Z V 1 a f)).trans ?_
  exact rightMate_whiskerLeft (cr (moveLabel 1 a).1 (V (moveLabel 1 a).2)).pt.1
    (cutObj _ _ R.S (dualSlit hi lo (moveLabel 1 a))) _

/-- **The mate of a morphism of a strand**, moved by the neutral element. -/
def strandMate {x y : G × ι}
    (h : ((Crossing.structure' hγ.anchor cr).action.F x.1).obj (finSlit R E hi lo x.2) ⟶
      ((Crossing.structure' hγ.anchor cr).action.F y.1).obj (finSlit R E hi lo y.2)) :
    cutObj (_root_.StateSum.Graded.label R.S E)
        (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S
          (dualSlit hi lo (moveLabel 1 y)) ⟶
      cutObj (_root_.StateSum.Graded.label R.S E)
        (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S
          (dualSlit hi lo (moveLabel 1 x)) :=
  letI := strandPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j) hi lo
    (scalarDim_reps_ne_zero hγ R) (moveLabel 1 x)
  letI := strandPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j) hi lo
    (scalarDim_reps_ne_zero hγ R) (moveLabel 1 y)
  rightMate (cr (moveLabel 1 x).1 (finSlit R E hi lo (moveLabel 1 x).2)).pt.1 _
    (cr (moveLabel 1 y).1 (finSlit R E hi lo (moveLabel 1 y).2)).pt.1 _
    (((Crossing.structure' hγ.anchor cr).action.γ 1 x.1).inv.app (finSlit R E hi lo x.2) ≫
      ((Crossing.structure' hγ.anchor cr).action.F 1).map h ≫
      ((Crossing.structure' hγ.anchor cr).action.γ 1 y.1).hom.app (finSlit R E hi lo y.2)).f

variable {x y : G × ι}
  (h : ((Crossing.structure' hγ.anchor cr).action.F x.1).obj (finSlit R E hi lo x.2) ⟶
    ((Crossing.structure' hγ.anchor cr).action.F y.1).obj (finSlit R E hi lo y.2))
  (r : List (G × ι))

/-- The mate of a morphism of a strand next to a row. -/
theorem rowMate_whiskerRight :
    rowMate hγ R cr E hi lo (x :: r) (y :: r)
        (h ▷ rowObj (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r) =
      slotsObj (_root_.StateSum.Graded.label R.S E)
        (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S
        (dualRow hi lo (r.map (moveLabel 1))) (𝟙_ C) ◁ strandMate hγ R cr E hi lo h := by
  let Z := Crossing.structure' hγ.anchor cr
  let V := finSlit R E hi lo
  let _ := finRowPairing hγ R cr E hi lo (r.map (moveLabel 1))
  let _ := strandPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j) hi lo
    (scalarDim_reps_ne_zero hγ R) (moveLabel 1 x)
  let _ := strandPairing R.isRepresentative hγ.anchor cr (fun j => R.finTraceDual j) hi lo
    (scalarDim_reps_ne_zero hγ R) (moveLabel 1 y)
  let _ := finRowPairing hγ R cr E hi lo ((x :: r).map (moveLabel 1))
  let _ := finRowPairing hγ R cr E hi lo ((y :: r).map (moveLabel 1))
  refine (congrArg (fun m : rowObj Z V ((x :: r).map (moveLabel 1)) ⟶
      rowObj Z V ((y :: r).map (moveLabel 1)) =>
    rightMate (rowObj Z V ((x :: r).map (moveLabel 1))).1 _
      (rowObj Z V ((y :: r).map (moveLabel 1))).1 _ m.f)
    (rowMoveIso_whiskerRight Z V 1 h r)).trans ?_
  exact rightMate_whiskerRight (X := (cr (moveLabel 1 x).1 (V (moveLabel 1 x).2)).pt.1)
    (Y := (cr (moveLabel 1 y).1 (V (moveLabel 1 y).2)).pt.1) _
    (rowObj Z V (r.map (moveLabel 1))).1
    (slotsObj _ _ R.S (dualRow hi lo (r.map (moveLabel 1))) (𝟙_ C))

/-- **The mate of a morphism at one strand of a row.** -/
theorem rowMate_placeHom : ∀ r₁ : List (G × ι),
    rowMate hγ R cr E hi lo (r₁ ++ x :: r) (r₁ ++ y :: r)
        (placeHom (Crossing.structure' hγ.anchor cr) (finSlit R E hi lo) r h r₁) =
      slotHom (_root_.StateSum.Graded.label R.S E)
        (fun j => ((_root_.StateSum.Graded.label R.S E j)ᘁ : C)) R.S hi lo r
        (strandMate hγ R cr E hi lo h) (𝟙_ C) r₁
  | [] => rowMate_whiskerRight hγ R cr E hi lo h r
  | a :: r₁ => (rowMate_whiskerLeft hγ R cr E hi lo a _).trans
    (congrArg (· ▷ _) (rowMate_placeHom r₁))

end FurtherTheorems.GraphHQFT

end
