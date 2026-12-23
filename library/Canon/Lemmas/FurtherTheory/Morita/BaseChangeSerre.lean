/-
The image of the Calabi–Yau object of a commutative separable Frobenius algebra under extension of
scalars.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauImage
import Canon.Lemmas.FurtherTheory.Morita.CommutativeSerreBase

/-!
# Calabi–Yau objects under extension of scalars

Let `K` be a commutative algebra over a commutative ring `k`, and `A` a commutative `k`-algebra with
a Frobenius form.  Extension of scalars carries the Calabi–Yau object of `A` and a unit `u` to that
of `K ⊗ A` and `1 ⊗ u`.

## Main results

* `FurtherTheory.MoritaBaseChange.serreSquarePasting_eq_serreCell`: the comparison of Serre
  composites is a pasting of seven squares, each of which preserves the marked elements.
* `FurtherTheory.MoritaBaseChange.isCalabiYauImage`: the image of the Calabi–Yau object.
-/

universe u

open CategoryTheory Bicategory MulOpposite
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherTheory.MoritaBaseChange

open Morita Morita.Alg2 Morita.Bimodule TensorComparison

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000

variable {k : Type u} [CommRing k] (K : Type u) [CommRing K] [Algebra k K]

section Composites

variable {X' X'' : Alg2.{u} k}

instance preservesTensorCompLeft (Z X : Alg2.{u} k) (x : X ⟶ X') (y : X' ⟶ X'') [Based x]
    [Based y] : Preserves ((tensorAssociator k).tensorCompLeft Z x y).hom := by
  unfold TensorAssociator.tensorCompLeft
  infer_instance

instance preservesTensorCompRight (X : Alg2.{u} k) (x : X ⟶ X') (y : X' ⟶ X'') (Z : Alg2.{u} k)
    [Based x] [Based y] : Preserves ((tensorAssociator k).tensorCompRight x y Z).hom := by
  unfold TensorAssociator.tensorCompRight
  infer_instance

end Composites

section Squares

variable (X Y : Alg2.{u} k) {Y₁ Z₁ : Alg2.{u} k} {Y' Z' : Alg2.{u} K}

/-- The naturality square of the comparison at `1 ⊗ f`. -/
def chiNatLeft (f : Y₁ ⟶ Z₁) :
    (tensorAssociator K).tensorHom (𝟙 ((functor k K).obj X)) ((functor k K).map f) ≫
        chiApp K X Z₁ ≅
      chiApp K X Y₁ ≫ (functor k K).map ((tensorAssociator k).tensorHom (𝟙 X) f) :=
  whiskerRightIso ((tensorAssociator K).tensorHomIso ((functor k K).mapId X).symm (Iso.refl _)) _ ≪≫
    chiNat K (𝟙 X) f

/-- The naturality square of the comparison at `f ⊗ 1`. -/
def chiNatRight (f : Y₁ ⟶ Z₁) :
    (tensorAssociator K).tensorHom ((functor k K).map f) (𝟙 ((functor k K).obj X)) ≫
        chiApp K Z₁ X ≅
      chiApp K Y₁ X ≫ (functor k K).map ((tensorAssociator k).tensorHom f (𝟙 X)) :=
  whiskerRightIso ((tensorAssociator K).tensorHomIso (Iso.refl _) ((functor k K).mapId X).symm) _ ≪≫
    chiNat K f (𝟙 X)

instance preservesChiNatLeft (f : Y₁ ⟶ Z₁) [Based f] : Preserves (chiNatLeft K X f).hom := by
  unfold chiNatLeft
  infer_instance

instance preservesChiNatRight (f : Y₁ ⟶ Z₁) [Based f] : Preserves (chiNatRight K X f).hom := by
  unfold chiNatRight
  infer_instance

/-- The square of the comparison of Serre composites at `1 ⊗ f`. -/
def squareLeft (f : Y₁ ⟶ Z₁) (f' : Y' ⟶ Z') (p : Y' ⟶ (functor k K).obj Y₁)
    (q : Z' ⟶ (functor k K).obj Z₁) (ε : f' ≫ q ≅ p ≫ (functor k K).map f) :
    ((tensorAssociator K).tensorHom (𝟙 ((functor k K).obj X)) p ≫ chiApp K X Y₁) ≫
        (functor k K).map ((tensorAssociator k).tensorHom (𝟙 X) f) ≅
      (tensorAssociator K).tensorHom (𝟙 ((functor k K).obj X)) f' ≫
        (tensorAssociator K).tensorHom (𝟙 ((functor k K).obj X)) q ≫ chiApp K X Z₁ :=
  Iso.refl _ ≪⊗≫ whiskerLeftIso ((tensorAssociator K).tensorHom (𝟙 ((functor k K).obj X)) p)
      (chiNatLeft K X f).symm ≪⊗≫
    whiskerRightIso (((tensorAssociator K).tensorCompLeft ((functor k K).obj X) p
        ((functor k K).map f)).symm ≪≫
      (tensorAssociator K).tensorHomIso (Iso.refl (𝟙 ((functor k K).obj X))) ε.symm ≪≫
      (tensorAssociator K).tensorCompLeft ((functor k K).obj X) f' q) (chiApp K X Z₁) ≪⊗≫
    Iso.refl _

instance preservesSquareLeft (f : Y₁ ⟶ Z₁) (f' : Y' ⟶ Z') (p : Y' ⟶ (functor k K).obj Y₁)
    (q : Z' ⟶ (functor k K).obj Z₁) (ε : f' ≫ q ≅ p ≫ (functor k K).map f) [Based f] [Based f']
    [Based p] [Based q] [Preserves ε.hom] : Preserves (squareLeft K X f f' p q ε).hom := by
  unfold squareLeft
  infer_instance

/-- The first square: the right unit cell for the inverse right unitor. -/
def squareOne : 𝟙 ((functor k K).obj X) ≫ (functor k K).map ((tensorUnit k).rInvApp X) ≅
    (tensorUnit K).rInvApp ((functor k K).obj X) ≫
      (tensorAssociator K).tensorHom (𝟙 ((functor k K).obj X)) (unitApp k K) ≫
        chiApp K X (tensorUnit k).unit :=
  λ_ _ ≪≫ deltaFigCell K X

instance preservesSquareOne : Preserves (squareOne K X).hom := by
  unfold squareOne
  infer_instance

/-- The third square: the associativity cell for the inverse associator. -/
def squareThree :
    ((tensorAssociator K).tensorHom (𝟙 ((functor k K).obj X)) (chiApp K X Y) ≫
        chiApp K X ((tensorAssociator k).tensorObj X Y)) ≫
        (functor k K).map ((tensorAssociator k).assocInvApp X X Y) ≅
      (tensorAssociator K).assocInvApp ((functor k K).obj X) ((functor k K).obj X)
          ((functor k K).obj Y) ≫
        (tensorAssociator K).tensorHom (chiApp K X X) (𝟙 ((functor k K).obj Y)) ≫
          chiApp K ((tensorAssociator k).tensorObj X X) Y :=
  Iso.refl _ ≪⊗≫
    whiskerRightIso ((tensorAssociator K).assocCounitIso ((functor k K).obj X)
        ((functor k K).obj X) ((functor k K).obj Y)).symm
      (((tensorAssociator K).tensorHom (𝟙 ((functor k K).obj X)) (chiApp K X Y) ≫
        chiApp K X ((tensorAssociator k).tensorObj X Y)) ≫
          (functor k K).map ((tensorAssociator k).assocInvApp X X Y)) ≪⊗≫
    whiskerLeftIso ((tensorAssociator K).assocInvApp ((functor k K).obj X) ((functor k K).obj X)
        ((functor k K).obj Y))
      (whiskerRightIso (omegaCell K X X Y).symm
        ((functor k K).map ((tensorAssociator k).assocInvApp X X Y))) ≪⊗≫
    whiskerLeftIso ((tensorAssociator K).assocInvApp ((functor k K).obj X) ((functor k K).obj X)
          ((functor k K).obj Y) ≫
        (tensorAssociator K).tensorHom (chiApp K X X) (𝟙 ((functor k K).obj Y)) ≫
          chiApp K ((tensorAssociator k).tensorObj X X) Y)
      (((functor k K).mapComp ((tensorAssociator k).assocApp X X Y)
          ((tensorAssociator k).assocInvApp X X Y)).symm ≪≫
        (functor k K).map₂Iso ((tensorAssociator k).assocUnitIso X X Y).symm ≪≫
          (functor k K).mapId _) ≪⊗≫ Iso.refl _

instance preservesSquareThree : Preserves (squareThree K X Y).hom := by
  unfold squareThree
  infer_instance

/-- The fourth square: the braiding cell tensored with an identity. -/
def squareFour :
    ((tensorAssociator K).tensorHom (chiApp K X X) (𝟙 ((functor k K).obj Y)) ≫
        chiApp K ((tensorAssociator k).tensorObj X X) Y) ≫
        (functor k K).map ((tensorAssociator k).tensorHom ((braiding k).bApp X X) (𝟙 Y)) ≅
      (tensorAssociator K).tensorHom ((braiding K).bApp ((functor k K).obj X)
          ((functor k K).obj X)) (𝟙 ((functor k K).obj Y)) ≫
        (tensorAssociator K).tensorHom (chiApp K X X) (𝟙 ((functor k K).obj Y)) ≫
          chiApp K ((tensorAssociator k).tensorObj X X) Y :=
  Iso.refl _ ≪⊗≫
    whiskerLeftIso ((tensorAssociator K).tensorHom (chiApp K X X) (𝟙 ((functor k K).obj Y)))
      (chiNatRight K Y ((braiding k).bApp X X)).symm ≪⊗≫
    whiskerRightIso (((tensorAssociator K).tensorCompRight (chiApp K X X)
          ((functor k K).map ((braiding k).bApp X X)) ((functor k K).obj Y)).symm ≪≫
        (tensorAssociator K).tensorHomIso (braidCell K X X).symm
          (Iso.refl (𝟙 ((functor k K).obj Y))) ≪≫
        (tensorAssociator K).tensorCompRight ((braiding K).bApp ((functor k K).obj X)
          ((functor k K).obj X)) (chiApp K X X) ((functor k K).obj Y))
      (chiApp K ((tensorAssociator k).tensorObj X X) Y) ≪⊗≫ Iso.refl _

instance preservesSquareFour : Preserves (squareFour K X Y).hom := by
  unfold squareFour
  infer_instance

/-- The fifth square: the associativity cell. -/
def squareFive :
    ((tensorAssociator K).tensorHom (chiApp K X X) (𝟙 ((functor k K).obj Y)) ≫
        chiApp K ((tensorAssociator k).tensorObj X X) Y) ≫
        (functor k K).map ((tensorAssociator k).assocApp X X Y) ≅
      (tensorAssociator K).assocApp ((functor k K).obj X) ((functor k K).obj X)
          ((functor k K).obj Y) ≫
        (tensorAssociator K).tensorHom (𝟙 ((functor k K).obj X)) (chiApp K X Y) ≫
          chiApp K X ((tensorAssociator k).tensorObj X Y) :=
  α_ _ _ _ ≪≫ (omegaCell K X X Y).symm.symm

instance preservesSquareFive : Preserves (squareFive K X Y).hom := by
  unfold squareFive
  infer_instance

/-- The seventh square: the right unit cell. -/
def squareSeven :
    ((tensorAssociator K).tensorHom (𝟙 ((functor k K).obj X)) (unitApp k K) ≫
        chiApp K X (tensorUnit k).unit) ≫ (functor k K).map ((tensorUnit k).rApp X) ≅
      (tensorUnit K).rApp ((functor k K).obj X) ≫ 𝟙 ((functor k K).obj X) :=
  α_ _ _ _ ≪≫ deltaCell K X ≪≫ (ρ_ _).symm

instance preservesSquareSeven : Preserves (squareSeven K X).hom := by
  unfold squareSeven
  infer_instance

end Squares

/-! ### The comparison of Serre composites -/

variable (A : Type u) [CommRing A] [Algebra k A]

instance basedEvK : Based (evK (k := k) K A) :=
  ⟨(1 : K ⊗[k] A)⟩

instance basedCoevK : Based (coevK (k := k) K A) :=
  ⟨(1 : K ⊗[k] A)⟩

instance preservesEvIso : Preserves (evIso (k := k) K A).hom :=
  Preserves.squareIso (l := evK (k := k) K A) (m := (functor k K).map (evA k A)) (ev_isHom K A) rfl

instance preservesCoevIso : Preserves (coevIso (k := k) K A).hom :=
  Preserves.squareIso (l := coevK (k := k) K A) (m := (functor k K).map (coevA k A))
    (coev_isHom K A) rfl

/-- The Serre composite of `K ⊗ A`, typed by extension of scalars. -/
abbrev serreK : (functor k K).obj (of k A) ⟶ (functor k K).obj (of k A) :=
  (tensorUnit K).rInvApp ((functor k K).obj (of k A)) ≫
    (tensorAssociator K).tensorHom (𝟙 ((functor k K).obj (of k A))) (coevK K A) ≫
    (tensorAssociator K).assocInvApp ((functor k K).obj (of k A)) ((functor k K).obj (of k A))
      ((functor k K).obj (of k A)) ≫
    (tensorAssociator K).tensorHom ((braiding K).bApp ((functor k K).obj (of k A))
      ((functor k K).obj (of k A))) (𝟙 ((functor k K).obj (of k A))) ≫
    (tensorAssociator K).assocApp ((functor k K).obj (of k A)) ((functor k K).obj (of k A))
      ((functor k K).obj (of k A)) ≫
    (tensorAssociator K).tensorHom (𝟙 ((functor k K).obj (of k A))) (evK K A) ≫
      (tensorUnit K).rApp ((functor k K).obj (of k A))

/-- The comparison of Serre composites for extension of scalars, as a pasting of seven squares. -/
def serreCell : (functor k K).map (serreA k A) ≅ serreK (k := k) K A :=
  (functor k K).mapComp _ _ ≪≫ whiskerLeftIso _ ((functor k K).mapComp _ _ ≪≫ whiskerLeftIso _
    ((functor k K).mapComp _ _ ≪≫ whiskerLeftIso _ ((functor k K).mapComp _ _ ≪≫ whiskerLeftIso _
      ((functor k K).mapComp _ _ ≪≫ whiskerLeftIso _ ((functor k K).mapComp _ _))))) ≪≫
    (λ_ _).symm ≪≫ pasteNat (squareOne K (of k A)) (pasteNat
      (squareLeft K (of k A) (coevA k A) (coevK K A) (unitApp k K) (chiApp K (of k A) (of k A))
        (coevIso K A))
      (pasteNat (squareThree K (of k A) (of k A)) (pasteNat (squareFour K (of k A) (of k A))
        (pasteNat (squareFive K (of k A) (of k A)) (pasteNat
          (squareLeft K (of k A) (evA k A) (evK K A) (chiApp K (of k A) (of k A)) (unitApp k K)
            (evIso K A))
          (squareSeven K (of k A))))))) ≪≫ ρ_ _

instance preservesSerreCell : Preserves (serreCell (k := k) K A).hom := by
  unfold serreCell
  infer_instance

/-- The comparison of Serre composites is the pasting of the squares above. -/
theorem serreSquarePasting_eq_serreCell :
    serreSquarePasting (C := monoidalBicategory k) (C' := monoidalBicategory K)
      (Br := moritaBraided k) (Br' := moritaBraided K) (chi k K).hom (unitApp k K) (omegaCell K)
      (deltaCell K) (braidCell K) (evA k A) (coevA k A) (evK K A) (coevK K A) (evIso K A)
      (coevIso K A) = serreCell (k := k) K A :=
  rfl

/-- The Serre composite of `K ⊗ A`, typed by extension of scalars, is the identity. -/
def serreIsoK : serreK (k := k) K A ≅ 𝟙 ((functor k K).obj (of k A)) :=
  serreIsoA K (K ⊗[k] A)

instance preservesSerreIsoK : Preserves (serreIsoK (k := k) K A).hom :=
  ⟨(preservesSerreIsoA K (K ⊗[k] A)).map_base⟩

instance cyclicSerreK : Cyclic (serreK (k := k) K A) :=
  cyclic_of_preserves (serreIsoK K A)

/-- Extension of scalars carries the trivialisation of the Serre composite of `A` to that of
`K ⊗ A`. -/
theorem map_serreIso : (serreCell (k := k) K A).symm ≪≫ (functor k K).map₂Iso (serreIsoA k A) ≪≫
    (functor k K).mapId (of k A) = serreIsoK K A :=
  Iso.ext (eq_of_preserves _ _)

/-- The comparison of Serre composites followed by the trivialisation for `K ⊗ A` is the extension
of the trivialisation for `A`. -/
theorem serreCell_trans_serreIsoK : serreCell (k := k) K A ≪≫ serreIsoK K A =
    (functor k K).map₂Iso (serreIsoA k A) ≪≫ (functor k K).mapId (of k A) :=
  Iso.ext (eq_of_preserves _ _)

variable {A}

/-- The unit `1 ⊗ u` of `K ⊗ A` of a unit `u` of `A`. -/
def unit (u : Aˣ) : (K ⊗[k] A)ˣ :=
  Units.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A).toMonoidHom u

/-- Multiplication by `1 ⊗ u`, typed by extension of scalars. -/
def mulUnitK (u : Aˣ) : 𝟙 ((functor k K).obj (of k A)) ≅ 𝟙 ((functor k K).obj (of k A)) :=
  mulUnit K (K ⊗[k] A) (unit K u)

/-- Extension of scalars carries multiplication by `u` to multiplication by `1 ⊗ u`. -/
theorem map_mulUnit (u : Aˣ) : (functor k K).map₂Iso (mulUnit k A u) ≪≫
    (functor k K).mapId (of k A) = (functor k K).mapId (of k A) ≪≫ mulUnitK K u :=
  Iso.ext <| hom₂_ext_apply fun y => LinearMap.congr_fun
    (f := BimoduleCat.Hom.toLinearMap ((functor k K).map₂Iso (mulUnit k A u) ≪≫
      (functor k K).mapId (of k A)).hom)
    (g := BimoduleCat.Hom.toLinearMap ((functor k K).mapId (of k A) ≪≫ mulUnitK K u).hom)
    (ext_one_tmul K fun a => by
      show (1 : K) ⊗ₜ[k] ((u : A) * a) = ((1 : K) ⊗ₜ[k] (u : A)) * ((1 : K) ⊗ₜ[k] a)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]) y

/-- Extension of scalars carries the trivialisation of the Serre composite of `A` by a unit `u` to
that of `K ⊗ A` by `1 ⊗ u`. -/
theorem map_triv (u : Aˣ) : serreIsoK K A ≪≫ mulUnitK K u = (serreCell (k := k) K A).symm ≪≫
    (functor k K).map₂Iso (serreIsoA k A ≪≫ mulUnit k A u) ≪≫ (functor k K).mapId (of k A) := by
  have h : (functor k K).map₂Iso (serreIsoA k A ≪≫ mulUnit k A u) =
      (functor k K).map₂Iso (serreIsoA k A) ≪≫ (functor k K).map₂Iso (mulUnit k A u) :=
    Iso.ext ((functor k K).map₂_comp _ _)
  rw [← map_serreIso, h, Iso.trans_assoc, Iso.trans_assoc, Iso.trans_assoc, map_mulUnit]

/-- The image of the Calabi–Yau object of `A` and `u` under extension of scalars is that of
`K ⊗ A` and `1 ⊗ u`. -/
theorem isCalabiYauImage (F : FrobeniusForm k A) (u : Aˣ) :
    (hom k K).IsCalabiYauImage (F.calabiYau u) ((frobeniusForm K F).calabiYau (unit K u)) :=
  ⟨evK K A, coevK K A, (SplitAlgebraDual.multPair K (K ⊗[k] A)).cuspLeft,
    (SplitAlgebraDual.multPair K (K ⊗[k] A)).cuspRight, coevK K A, adjK K F,
    (frobeniusForm K F).isFullyDualizableObject, evIso K A, coevIso K A, mateEquiv_evIso K F,
    congrArg (SymMonBicat.CalabiYauObject.mk (C := symMonBicat K)
      (frobeniusForm K F).adjointDualPair (frobeniusForm K F).isFullyDualizableObject)
      (map_triv K u)⟩

end FurtherTheory.MoritaBaseChange
