/-
The central functor of the linear Gray category of words.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.CentralActions
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.UnitValues

/-!
# The central functor of the linear Gray category of words

Left multiplications with central endomorphisms of a linear Gray monoid pass the words of free left
modules.  So the linear Gray category of words has a central functor from the central endomorphisms.

## Main definitions

* `Algebroid.leftHalf c hU`: the half-braiding of left multiplication with a word.
* `Algebroid.wordCore hA hG hs`: the central functor, as words of 2-morphisms.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)
open ActedFamily (Multiplier)

namespace Algebroid

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {ι : Type} {G : ι → Type u}
  {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent) {i j l : ι}

section

variable {hA} {P : (moduleFamily hA).FunctorClass} {c c' : D.CentralEnd} (f : c ⟶ c')

variable (hA P) in
/-- The comparison of left multiplications with the identity. -/
def leftUnit (i : ι) : 𝟙 (P.gray.unit i) ≅ (leftFunctor hA P i).obj (CentralEnd.unit D) :=
  eqToIso (leftTrans_unit hA i).symm

variable (hA P) in
/-- The comparison of left multiplications with a composite. -/
def leftMultiplicative (i : ι) (c c' : D.CentralEnd) :
    (leftFunctor hA P i).obj c ≫ (leftFunctor hA P i).obj c' ≅
      (leftFunctor hA P i).obj (CentralEnd.comp c c') :=
  eqToIso (leftTrans_comp hA c c' i).symm

/-- The comparison with the identity is trivial. -/
theorem cell_leftUnit (i : ι) : Cells.cell (leftUnit hA P i).hom = 1 :=
  have h : 𝟙 (P.gray.unit i) = (leftFunctor hA P i).obj (CentralEnd.unit D) :=
    (leftTrans_unit hA i).symm
  Cells.cell_eqToHom h

/-- The comparison with a composite is trivial. -/
theorem cell_leftMultiplicative (i : ι) (c c' : D.CentralEnd) :
    Cells.cell (leftMultiplicative hA P i c c').hom = 1 :=
  have h : (leftFunctor hA P i).obj c ≫ (leftFunctor hA P i).obj c' =
    (leftFunctor hA P i).obj (CentralEnd.comp c c') := (leftTrans_comp hA c c' i).symm
  Cells.cell_eqToHom h

/-! ### The half-braidings -/

section

variable (c) {U V : P.gray.hom i j} (hU : IsWord hA U.1) (hV : IsWord hA V.1)

/-- The half-braidings of left multiplications with words. -/
def leftHalf : (P.gray.actRight U).obj ((leftFunctor hA P i).obj c) ≅
    (P.gray.actLeft U).obj ((leftFunctor hA P j).obj c) :=
  Multiplier.half (hU.isCompatible c)

/-- The half-braidings are natural in the word. -/
theorem cell_leftHalf_natural (F : U ⟶ V) :
    right F (Cells.cell (leftHalf (P := P) c hU).hom) *
        Cells.crossInv P.gray F ((leftFunctor hA P j).obj c) =
      Cells.cross P.gray ((leftFunctor hA P i).obj c) F *
        left F (Cells.cell (leftHalf (P := P) c hV).hom) := by
  rw [← Cells.cell_swapRight, ← Cells.cell_swapLeft, Cells.right_cell, Cells.left_cell,
    ← Cells.cell_comp, ← Cells.cell_comp]
  refine congrArg Cells.cell (ActedFamily.FunctorClass.ext_evaluation fun X => ?_)
  refine (Cells.mapFun_whiskerRight_comp (ActedFamily.FunctorClass.evaluation X) (leftHalf c hU).hom
    F _).trans (Eq.trans ?_ (Cells.mapFun_comp_whiskerLeft (ActedFamily.FunctorClass.evaluation X) _
      (leftHalf c hV).hom).symm)
  refine (congrArg (fun t => _ * mapFun (ActedFamily.FunctorClass.evaluation X) t)
    (Cells.cell_swapLeft P.gray ((leftFunctor hA P j).obj c) F)).trans (Eq.trans ?_
      (congrArg (fun t => mapFun (ActedFamily.FunctorClass.evaluation X) t * _)
        (Cells.cell_swapRight P.gray ((leftFunctor hA P i).obj c) F)).symm)
  exact (multiplier hA c).halfApp_trans F X

/-- The half-braidings with a composite of words. -/
theorem cell_leftHalf_tensor {W : P.gray.hom j l} (hW : IsWord hA W.1)
    (h : IsWord hA (P.gray.tensor U W).1) : Cells.cell (leftHalf (P := P) c h).hom =
      tensorRight P.gray W (Cells.cell (leftHalf c hU).hom) *
        tensorLeft P.gray U (Cells.cell (leftHalf c hW).hom) := by
  have e : Cells.cell (eqToHom (P.gray.actRight_tensor U W _) ≫
      ((P.gray.right W).map U U).map (leftHalf c hU).hom ≫ eqToHom (P.gray.act_middle U W _) ≫
      ((P.gray.left U).map W W).map (leftHalf c hW).hom ≫
        eqToHom (P.gray.actLeft_tensor U W _).symm) =
      tensorRight P.gray W (Cells.cell (leftHalf c hU).hom) *
        tensorLeft P.gray U (Cells.cell (leftHalf c hW).hom) := by
    simp only [Cells.cell_comp, Cells.cell_eqToHom, one_mul, mul_one]
    rfl
  refine Eq.trans (congrArg Cells.cell (ActedFamily.FunctorClass.ext_evaluation fun X => ?_)) e
  refine Eq.trans ?_ (congrArg (mapFun (ActedFamily.FunctorClass.evaluation X)) e).symm
  exact ((multiplier hA c).cell_halfApp_comp U.1 W.1 X).trans (map_mul _ _ _).symm

variable {c} in
/-- The half-braidings are natural in the central endomorphism. -/
theorem cell_leftHalf_hom : tensorRight P.gray U (Cells.cell ((leftFunctor hA P i).map f)) *
      Cells.cell (leftHalf c' hU).hom =
    Cells.cell (leftHalf c hU).hom *
      tensorLeft P.gray U (Cells.cell ((leftFunctor hA P j).map f)) := by
  have e₁ : Cells.cell ((P.gray.actRight U).map ((leftFunctor hA P i).map f) ≫
      (leftHalf c' hU).hom) = tensorRight P.gray U (Cells.cell ((leftFunctor hA P i).map f)) *
        Cells.cell (leftHalf c' hU).hom := by rw [Cells.cell_comp, Cells.cell_actRight]
  have e₂ : Cells.cell ((leftHalf c hU).hom ≫ (P.gray.actLeft U).map ((leftFunctor hA P j).map f)) =
      Cells.cell (leftHalf c hU).hom * tensorLeft P.gray U
        (Cells.cell ((leftFunctor hA P j).map f)) := by rw [Cells.cell_comp, Cells.cell_actLeft]
  refine e₁.symm.trans ((congrArg Cells.cell
    (ActedFamily.FunctorClass.ext_evaluation fun X => ?_)).trans e₂)
  refine (congrArg (mapFun (ActedFamily.FunctorClass.evaluation X)) e₁).trans (Eq.trans ?_
    (congrArg (mapFun (ActedFamily.FunctorClass.evaluation X)) e₂).symm)
  refine (map_mul _ _ _).trans (Eq.trans ?_ (map_mul _ _ _).symm)
  exact Multiplier.halfApp_hom U.1 (C := multiplier hA c) (C' := multiplier hA c') (x := X)
    (halfIso_hom (hA j) f X) (halfIso_hom (hA i) f (U.1.obj X)) (Eq.trans (congrArg (mapFun U.1.fn)
      (cell_rightMap (hA j) f X)) ((hU.cell_actCell (f.app 0) X).trans
        (cell_rightMap (hA i) f (U.1.obj X)).symm))

/-- The half-braidings of a composite of central endomorphisms. -/
theorem cell_leftHalf_mul (c') : Cells.cell (leftHalf (P := P) (CentralEnd.comp c c') hU).hom =
    right ((P.gray.actRight U).obj ((leftFunctor hA P i).obj c')) (Cells.cell (leftHalf c hU).hom) *
      left ((P.gray.actLeft U).obj ((leftFunctor hA P j).obj c))
        (Cells.cell (leftHalf c' hU).hom) := by
  have h₁ : (P.gray.actRight U).obj ((leftFunctor hA P i).obj (CentralEnd.comp c c')) =
      (P.gray.actRight U).obj ((leftFunctor hA P i).obj c) ≫
        (P.gray.actRight U).obj ((leftFunctor hA P i).obj c') :=
    (congrArg (P.gray.actRight U).obj (leftTrans_comp hA c c' i)).trans
      (P.gray.actRight_comp U _ _)
  have h₂ : (P.gray.actLeft U).obj ((leftFunctor hA P j).obj (CentralEnd.comp c c')) =
      (P.gray.actLeft U).obj ((leftFunctor hA P j).obj c) ≫
        (P.gray.actLeft U).obj ((leftFunctor hA P j).obj c') :=
    (congrArg (P.gray.actLeft U).obj (leftTrans_comp hA c c' j)).trans
      (P.gray.actLeft_comp U _ _)
  have e : Cells.cell (eqToHom h₁ ≫ (leftHalf c hU).hom ▷ _ ≫ _ ◁ (leftHalf c' hU).hom ≫
      eqToHom h₂.symm) =
      right ((P.gray.actRight U).obj ((leftFunctor hA P i).obj c'))
        (Cells.cell (leftHalf c hU).hom) *
          left ((P.gray.actLeft U).obj ((leftFunctor hA P j).obj c))
            (Cells.cell (leftHalf c' hU).hom) := by
    simp only [Cells.cell_comp, Cells.cell_eqToHom, one_mul, mul_one, Cells.left_cell,
      Cells.right_cell]
  refine Eq.trans (congrArg Cells.cell (ActedFamily.FunctorClass.ext_evaluation fun X => ?_)) e
  refine Eq.trans ?_ (congrArg (mapFun (ActedFamily.FunctorClass.evaluation X)) e).symm
  refine Eq.trans ?_ ((map_mul _ _ _).trans (congrArg₂ (· * ·)
    (Cells.mapFun_right _ _ _) (Cells.mapFun_left _ _ _))).symm
  exact Multiplier.halfApp_mul U.1 (C := multiplier hA c) (C' := multiplier hA c')
    (C'' := multiplier hA (CentralEnd.comp c c')) (x := X) (cell_halfIso_comp c (hA j) c' X)
    (cell_halfIso_comp c (hA i) c' (U.1.obj X))

end

end

variable (hG : ∀ i, Nonempty (G i)) (hs : ∀ i, (A i).IsSplit)

open MonoidalCategory in
/-- The central functor of the linear Gray category of words. -/
def wordCore : Cells.CentralCore (wordGray hA hG hs) D.CentralEnd where
  fn := leftFunctor hA (words hA hG hs)
  linear := leftFunctor_linear
  unit i := leftUnit hA _ i
  mul i e e' := leftMultiplicative hA _ i e e'
  natural_left i {e₁ e₂} a e := by
    rw [cell_leftMultiplicative, cell_leftMultiplicative, mul_one, one_mul]
    exact (cell_leftFunctor_whiskerRight a e i).symm
  natural_right i e {e₁ e₂} a := by
    rw [cell_leftMultiplicative, cell_leftMultiplicative, mul_one, one_mul]
    exact (cell_leftFunctor_whiskerLeft e a i).symm
  associative i e e' e'' := by
    rw [cell_leftMultiplicative, cell_leftMultiplicative, cell_leftMultiplicative,
      cell_leftMultiplicative, map_one, map_one, mul_one, one_mul]
    exact cell_leftFunctor_eq_one _ i (leftTrans_assoc hA i e e' e'')
      (Cells.cell_associator_hom _ _ _)
  unit_left i e := by
    rw [cell_leftMultiplicative, cell_leftUnit, map_one, mul_one, one_mul]
    exact cell_leftFunctor_eq_one _ i (leftTrans_unit_comp hA i e) (Cells.cell_leftUnitor_hom _)
  unit_right i e := by
    rw [cell_leftMultiplicative, cell_leftUnit, map_one, mul_one, one_mul]
    exact cell_leftFunctor_eq_one _ i (leftTrans_comp_unit hA i e) (Cells.cell_rightUnitor_hom _)
  braided i e e' := by
    rw [cell_leftMultiplicative, cell_leftMultiplicative, mul_one, one_mul]
    exact cell_leftFunctor_braiding i e e'
  half e _ _ U := leftHalf e U.2
  half_natural e {_ _ U V} F := cell_leftHalf_natural e U.2 V.2 F
  half_tensor e {_ _ _} U V := cell_leftHalf_tensor e U.2 V.2 (U.2.comp V.2)
  half_hom {_ _} f _ _ U := cell_leftHalf_hom f U.2
  half_mul e e' i j U := by
    rw [cell_leftMultiplicative, cell_leftMultiplicative, map_one, map_one, mul_one, one_mul]
    exact cell_leftHalf_mul e U.2 e'

end Algebroid

end FurtherProofs.MultifusionClassification
