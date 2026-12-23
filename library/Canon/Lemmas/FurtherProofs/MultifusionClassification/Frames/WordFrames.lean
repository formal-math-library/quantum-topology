/-
The free left modules over an algebroid have a dual in the linear Gray category of words.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.Cancellation
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.UnitValues
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordEvaluations
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordTransformations
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.ArrowClasses

/-!
# Free left modules are frames

Let `e` be the element of a trivial algebroid. The free left modules at `g` over another algebroid
are a word from the one to the other, and the values at `g` are a word in the other direction. The
second is the dual of the first: the evaluation is the action, and the coevaluation is the unit of
the algebroid. One zigzag is the law of the unit. The other is an equivalence on each module, and
equal to its square, so it is the identity.

## Main definitions

* `Algebroid.IsRightUnit A η ρ`: the 1-morphism `η` is a unit on the right.
* `Algebroid.wordObject hA hG hs g r h`: a word as an object of the linear Gray category.
* `Algebroid.wordFrame hA hG hs he h g`: the free left modules at `g` as a frame.

## Main results

* `Algebroid.unitIso`: a unit on the right is a section of the evaluation of a free left module.
* `Algebroid.isEvaluation_word`: the free left modules at `g` have the values at `g` as dual.
-/

universe w u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right tensorLeft tensorRight mapFun)

/-- The class of a 1-morphism does not depend on the names of its ends. -/
theorem cls_of_arr {B : Type*} [Bicategory B] {a b a' b' : B} {f : a ⟶ b} {f' : a' ⟶ b'}
    (h : arr f = arr f') : ArrowClasses.cls f = ArrowClasses.cls f' := by
  cases h
  rfl

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)}

section

variable {G : Type u} {A : Algebroid D G}

/-- The 1-morphism `η` from the unit object is a unit on the right for the multiplications of the
algebroid, by the 2-morphisms `ρ`. -/
structure IsRightUnit (A : Algebroid D G) {g : G} (η : D.unit 0 ⟶ A.obj g g)
    (ρ : G → Cell (D.hom 0 0)) : Prop where
  /-- The source. -/
  dom (h : G) : arr (ρ h).dom = hcomp (leftArr D (A.obj h g) (arr η)) (A.mul h g g)
  /-- The target. -/
  cod (h : G) : arr (ρ h).cod = idArr (A.obj h g)
  /-- The 2-morphisms are invertible. -/
  isIso (h : G) : IsIso (ρ h).hom
  /-- They are compatible with multiplications on the left. -/
  mul (h j : G) : left (leftArr D (A.obj h j) (leftArr D (A.obj j g) (arr η))).hom
          (Cells.cell (A.assoc h j g g).hom) *
        right (A.mul h j g).hom (tensorLeft D (A.obj h j) (Cells.cell (ρ j).hom)) =
      right (A.mul h g g).hom (Cells.crossInv D (A.mul h j g).hom η) *
        left (A.mul h j g).hom (Cells.cell (ρ h).hom)

namespace IsRightUnit

variable {g : G} {η : D.unit 0 ⟶ A.obj g g} {ρ : G → Cell (D.hom 0 0)} (hη : A.IsRightUnit η ρ)

include hη

/-- The source of the 2-morphisms. -/
theorem src (h : G) : (ρ h).src = A.obj h g :=
  (congrArg Quiver.Total.left (hη.dom h)).trans ((left_hcomp _ _).trans (D.tensor_unit _))

/-- The target of the 2-morphisms. -/
theorem tgt (h : G) : (ρ h).tgt = A.obj h g := congrArg Quiver.Total.right (hη.cod h)

end IsRightUnit

variable {g : G}

/-- A 1-morphism from the unit object, multiplied by an object on the right. -/
def unitHom (η : D.unit 0 ⟶ A.obj g g) (s : D.hom 0 0) : s ⟶ A.value (g, s) g :=
  castArr (((D.right s).map _ _).obj η) (D.unit_tensor s) rfl

/-- The product with an object, with its ends. -/
theorem arr_unitHom (η : D.unit 0 ⟶ A.obj g g) (s : D.hom 0 0) :
    arr (A.unitHom η s) = rightArr D s (arr η) := arr_castArr _ _ _

variable {η : D.unit 0 ⟶ A.obj g g} {ρ : G → Cell (D.hom 0 0)} (hη : A.IsRightUnit η ρ)

/-- The isomorphisms for a unit on the right. -/
noncomputable def unitApp (hη : A.IsRightUnit η ρ) (s : D.hom 0 0) (h : G) :
    ((D.left (A.obj h g)).map _ _).obj (A.unitHom η s) ≫ A.action (g, s) h g ≅
      𝟙 (A.value (g, s) h) :=
  haveI := hη.isIso h
  castIso (((D.right s).map _ _).mapIso (asIso (ρ h).hom))
    ((congrArg (rightArr D s) (hη.dom h)).trans ((rightArr_hcomp_of D s
      (A.mul_left h g g).symm).trans ((congrArg₂ hcomp
        ((leftArr_rightArr D (A.obj h g) s (arr η)).symm.trans
          (congrArg (leftArr D (A.obj h g)) (A.arr_unitHom η s).symm))
        ((A.arr_action (g, s) h g).trans (congrArg (rightArr D s) (arr_castArr _ _ _))).symm).trans
          (arr_comp_eq _ _).symm)))
    ((congrArg (rightArr D s) (hη.cod h)).trans (congrArg arr ((D.right s).map_id (A.obj h g))))

/-- The isomorphisms for a unit on the right, in words. -/
theorem cell_unitApp (s : D.hom 0 0) (h : G) :
    Cells.cell (A.unitApp hη s h).hom = tensorRight D s (Cells.cell (ρ h).hom) :=
  cell_of_cell (cell_castIso_hom _ _ _)

/-- **A unit is a section of the evaluation** of a free left module. -/
noncomputable def unitIso (hA : A.IsCoherent) (s : D.hom 0 0) :
    (A.freeHom g (A.unitHom η s)).comp (evaluation hA (g, s) g) ≅ ModuleHom.id (g, s) :=
  isoMk (A.unitApp hη s) fun h j => by
    refine (congrArg₂ (left _ · * ·) (A.cell_unitApp hη s h) (cell_id_nat h j)).trans
      ((mul_one _).trans (Eq.trans ?_ (congrArg₂ (· * ·) ((A.freeHom g (A.unitHom η s)).cell_compNat
        (evaluation hA (g, s) g) h j) (congrArg (fun x => right _ (tensorLeft D _ x))
          (A.cell_unitApp hη s j))).symm))
    have e : right (A.mul h g g).hom (Cells.cross D (A.mul h j g).hom η) *
        left (leftArr D (A.obj h j) (leftArr D (A.obj j g) (arr η))).hom
          (Cells.cell (A.assoc h j g g).hom) *
        right (A.mul h j g).hom (tensorLeft D (A.obj h j) (Cells.cell (ρ j).hom)) =
      left (A.mul h j g).hom (Cells.cell (ρ h).hom) := by
      rw [mul_assoc, hη.mul, ← mul_assoc, ← map_mul, Cells.cross_mul_crossInv, map_one, one_mul]
    have e' := congrArg (tensorRight D s) e.symm
    rw [map_mul, map_mul] at e'
    refine Eq.trans ?_ (e'.trans (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_))
    · exact (tensorRight_left ((A.mul_right h j g).trans (hη.src h).symm)
        ((congrArg (rightArr D s) (arr_castArr _ _ _).symm).trans
          (A.arr_action (g, s) h j).symm)).symm
    · refine (tensorRight_right ?_ ?_).trans (congrArg (right _) ?_)
      · exact (congrArg (D.tensor · _) (A.mul_right h j g)).trans (A.mul_left h g g).symm
      · exact (congrArg (rightArr D s) (arr_castArr _ _ _).symm).trans
          (A.arr_action (g, s) h g).symm
      · refine (Cells.tensorRight_cross D s _ η).trans (Eq.trans ?_
          (A.cell_freeNat g (A.unitHom η s) h j).symm)
        exact (cross_of_arr_left (arr_castArr _ _ _).symm _).trans
          (cross_of_arr _ (A.arr_unitHom η s).symm)
    · refine (tensorRight_left (p := leftArr D (A.obj h j) (leftArr D (A.obj j g) (arr η)))
        (A.assoc_src h j g g).symm ?_).trans
          (congrArg (left _) (cell_evaluation_nat hA (g, s) g h j).symm)
      change _ = leftArr D (A.obj h j) (leftArr D (A.obj j g) (arr (A.unitHom η s)))
      rw [A.arr_unitHom, leftArr_rightArr, leftArr_rightArr]
    · refine (tensorRight_right (θ := ((D.left (A.obj h j)).map _ _).map (ρ j).hom) ?_ ?_).trans
        (congrArg (right _) (Cells.tensorLeft_tensorRight D (A.obj h j) s
          (Cells.cell (ρ j).hom)).symm)
      · exact (congrArg (D.tensor _) (hη.tgt j)).trans (A.mul_left h j g).symm
      · exact (congrArg (rightArr D s) (arr_castArr _ _ _).symm).trans
          (A.arr_action (g, s) h j).symm

/-- Coherent algebroids have units. -/
theorem IsCoherent.exists_isRightUnit (hA : A.IsCoherent) (g : G) :
    ∃ (η : D.unit 0 ⟶ A.obj g g) (ρ : G → Cell (D.hom 0 0)), A.IsRightUnit η ρ ∧
      ∀ X : G × D.hom 0 0,
        Nonempty (A.unitHom η (A.value X g) ≫ A.action X g g ≅ 𝟙 (A.value X g)) := by
  obtain ⟨η, ρ, h₁, h₂, h₃⟩ := hA.exists_unit g
  refine ⟨η, ρ, ⟨fun h => (h₁ h).1, fun h => (h₁ h).2.1, fun h => (h₁ h).2.2, h₂⟩, fun X => ?_⟩
  obtain ⟨c, hc, h₄, h₅⟩ := h₃ X.1
  refine ⟨castIso (((D.right X.2).map _ _).mapIso (asIso c.hom)) ?_ ?_⟩
  · refine (congrArg (rightArr D X.2) h₅).trans ((rightArr_hcomp_of D X.2
      (A.mul_left g g X.1).symm).trans ((congrArg₂ hcomp ?_ ?_).trans (arr_comp_eq _ _).symm))
    · exact (rightArr_rightArr D _ _ _).trans (A.arr_unitHom η (A.value X g)).symm
    · exact (congrArg (rightArr D X.2) (arr_castArr _ _ _).symm).trans (A.arr_action X g g).symm
  · exact (congrArg (rightArr D X.2) h₄).trans (congrArg arr ((D.right X.2).map_id _))

/-- Squares of maps between endomorphisms of free left modules commute if their values do. -/
theorem square_ext (hA : A.IsCoherent) {X Y : modules hA} (p : X ⟶ Y) {a b : X ⟶ X} {a' b' : Y ⟶ Y}
    (κ : a ⟶ b) (κ' : a' ⟶ b') (n : a ≫ p ⟶ p ≫ a') (n' : b ≫ p ⟶ p ≫ b')
    (H : ∀ h, right (ModuleHom.app p h) (mapFun (valueFun hA h) (Cells.cell κ)) *
      mapFun (valueFun hA h) (Cells.cell n') = mapFun (valueFun hA h) (Cells.cell n) *
        left (ModuleHom.app p h) (mapFun (valueFun hA h) (Cells.cell κ'))) :
    right p (Cells.cell κ) * Cells.cell n' = Cells.cell n * left p (Cells.cell κ') := by
  rw [Cells.right_cell, Cells.left_cell, ← Cells.cell_comp, ← Cells.cell_comp]
  refine congrArg Cells.cell (ext_valueFun hA fun h => ?_)
  rw [Cells.cell_comp, Cells.cell_comp, map_mul, map_mul, ← Cells.right_cell, ← Cells.left_cell,
    Cells.mapFun_right, Cells.mapFun_left]
  exact H h

end

end Algebroid

namespace ActedFamily.Trans

variable {k : Type w} [Field k] {ι : Type} {S : Type u} [Quiver.{u} S]
  {M : ActedFamily.{w, u} k ι S} {i j : ι} {U V U' V' : M.Fun i j}

/-- A transformation, with other names for its ends. -/
def rename (F : Trans U V) (hU : U = U') (hV : V = V') : Trans U' V' := by
  subst hU hV
  exact F

variable (F : Trans U V) (hU : U = U') (hV : V = V')

/-- The components do not depend on the names of the ends. -/
theorem arr_rename_app (x : M.hom j) : arr ((F.rename hU hV).app x) = arr (F.app x) := by
  subst hU hV
  rfl

/-- The naturality does not depend on the names of the ends. -/
theorem cell_rename_nat {x y : M.hom j} (p : x ⟶ y) :
    Cells.cell ((F.rename hU hV).nat p).hom = Cells.cell (F.nat p).hom := by
  subst hU hV
  rfl

/-- The transformation does not depend on the names of the ends. -/
theorem arr_rename (P : M.FunctorClass) (h : P.mem U) (h' : P.mem V) (hU' : P.mem U')
    (hV' : P.mem V') : arr (B := P.gray.hom i j) (a := ⟨U', hU'⟩) (b := ⟨V', hV'⟩)
      (F.rename hU hV) = arr (B := P.gray.hom i j) (a := ⟨U, h⟩) (b := ⟨V, h'⟩) F := by
  subst hU hV
  rfl

end ActedFamily.Trans

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {ι : Type}
  {G : ι → Type u} {A : ∀ i, Algebroid D (G i)} (hA : ∀ i, (A i).IsCoherent) {i j o : ι} {e : G o}

section

variable (he : (A o).IsTrivial e)

include he in
/-- The object of the product of a free module and a value. -/
theorem tensor_wordObject_eq : D.tensor (D.unit 0) (D.tensor ((A o).obj e e) (D.unit 0)) =
    D.unit 0 := by
  rw [he.obj, D.tensor_unit, D.tensor_unit]

/-- The evaluation of a free left module on a value. -/
noncomputable def wordEv (g : G i) : ActedFamily.Trans
    ((word hA g (D.unit 0) e).comp (word hA e (D.unit 0) g)) (ActedFamily.Fun.id _ i) :=
  (evalTrans hA g (tensor_wordObject_eq he)).rename (word_comp hA g _ e e _ g).symm rfl

/-- The coevaluation of a free left module. -/
noncomputable def wordCoev (g : G i) (η : D.unit 0 ⟶ (A i).obj g g) : ActedFamily.Trans
    (ActedFamily.Fun.id _ o) ((word hA e (D.unit 0) g).comp (word hA g (D.unit 0) e)) :=
  (wordTrans hA e e (castArr η rfl (by rw [D.tensor_unit, D.unit_tensor]))).rename
    (word_eq_id hA he) (word_comp hA e _ g g _ e).symm

/-- The values of the evaluation of a free left module on a value. -/
theorem arr_wordEv (g : G i) (X : modules (hA i)) :
    arr ((wordEv hA he g).app X) = arr (B := modules (hA i)) (evaluation (hA i) X g) :=
  (ActedFamily.Trans.arr_rename_app (M := moduleFamily hA)
    (evalTrans hA g (tensor_wordObject_eq he)) (word_comp hA g _ e e _ g).symm rfl X).trans
      (arr_evalApp (hA i) g (tensor_wordObject_eq he) X)

/-- The naturality of the evaluation of a free left module on a value. -/
theorem cell_wordEv_nat (g : G i) {X Y : modules (hA i)} (p : X ⟶ Y) (h : G i) :
    mapFun (valueFun (hA i) h) (Cells.cell ((wordEv hA he g).nat p).hom) =
      Cells.cell (ModuleHom.nat p h g).hom :=
  (congrArg (mapFun (valueFun (hA i) h)) (ActedFamily.Trans.cell_rename_nat (M := moduleFamily hA)
    (evalTrans hA g (tensor_wordObject_eq he)) (word_comp hA g _ e e _ g).symm rfl p)).trans
      (mapFun_evalAppNat (hA i) g _ p h)

/-- The values of the coevaluation of a free left module. -/
theorem arr_wordCoev (g : G i) (η : D.unit 0 ⟶ (A i).obj g g) (X : modules (hA o)) :
    arr ((wordCoev hA he g η).app X) =
      mapArr (freeFun e (hA o)) (rightArr D ((A o).value X e) (arr η)) :=
  (ActedFamily.Trans.arr_rename_app (M := moduleFamily hA) (wordTrans hA e e (castArr η rfl _))
    (word_eq_id hA he) (word_comp hA e _ g g _ e).symm X).trans
      (congrArg (fun t => mapArr (freeFun e (hA o)) (rightArr D ((A o).value X e) t))
        (arr_castArr η rfl _))

/-- The naturality of the coevaluation of a free left module. -/
theorem cell_wordCoev_nat (g : G i) (η : D.unit 0 ⟶ (A i).obj g g) {X Y : modules (hA o)}
    (p : X ⟶ Y) (h : G o) :
    mapFun (valueFun (hA o) h) (Cells.cell ((wordCoev hA he g η).nat p).hom) =
      tensorLeft D ((A o).obj h e) (Cells.cross D η (ModuleHom.app p e)) := by
  refine (congrArg (mapFun (valueFun (hA o) h)) (ActedFamily.Trans.cell_rename_nat
    (M := moduleFamily hA) (wordTrans hA e e (castArr η rfl _)) (word_eq_id hA he)
      (word_comp hA e _ g g _ e).symm p)).trans ((cell_wordNat hA e e _ p h).trans ?_)
  exact congrArg _ (cross_of_arr_left (arr_castArr _ _ _) _)

/-- The second zigzag of the evaluation and the coevaluation. -/
noncomputable def wordZigzag (g : G i) (η : D.unit 0 ⟶ (A i).obj g g) :
    ActedFamily.Trans (word hA g (D.unit 0) e) (word hA g (D.unit 0) e) :=
  (ActedFamily.Trans.under (word hA g (D.unit 0) e) (wordCoev hA he g η)).comp
    ((wordEv hA he g).after (word hA g (D.unit 0) e))

variable {g : G i} {η : D.unit 0 ⟶ (A i).obj g g} {ρ : G i → Cell (D.hom 0 0)}

/-- The values of the coevaluation of a free left module, in the free left modules at `g`. -/
theorem arr_under_wordCoev (X : modules (hA o)) :
    arr ((ActedFamily.Trans.under (word hA g (D.unit 0) e) (wordCoev hA he g η)).app X) =
      arr (B := modules (hA i)) ((A i).freeHom g ((A i).unitHom η
        (D.tensor (D.unit 0) ((A o).value X e)))) := by
  have h : leftArr D (D.unit 0) (leftArr D ((A o).obj e e) (rightArr D ((A o).value X e) (arr η))) =
      arr ((A i).unitHom η (D.tensor (D.unit 0) ((A o).value X e))) := by
    rw [he.obj, leftArr_unit, leftArr_unit, arr_unitHom, D.unit_tensor]
  exact (congrArg (mapArr (wordFun (hA o) (hA i) g (D.unit 0) e)) (arr_wordCoev hA he g η X)).trans
    (congrArg (mapArr (freeFun g (hA i))) h)

/-- The values of the second zigzag. -/
theorem arr_wordZigzag (X : modules (hA o)) : arr ((wordZigzag hA he g η).app X) =
    arr (B := modules (hA i)) (((A i).freeHom g ((A i).unitHom η (D.tensor (D.unit 0)
      ((A o).value X e)))).comp (evaluation (hA i) (g, D.tensor (D.unit 0) ((A o).value X e)) g)) :=
  (arr_comp_eq (B := modules (hA i)) _ _).trans ((congrArg₂ hcomp (arr_under_wordCoev hA he X)
    (arr_wordEv hA he g _)).trans (arr_comp_eq (B := modules (hA i)) _ _).symm)

/-- The naturality of the second zigzag. -/
theorem cell_wordZigzag_nat {X Y : modules (hA o)} (p : X ⟶ Y) (h : G i) :
    mapFun (valueFun (hA i) h) (Cells.cell ((wordZigzag hA he g η).nat p).hom) =
      Cells.cross D ((((D.left ((A i).obj h g)).map _ _).obj η) ≫ (A i).mulHom h g g)
        (((D.left (D.unit 0)).map _ _).obj (ModuleHom.app p e)) := by
  have e₁ := ActedFamily.Trans.cell_compNat (ActedFamily.Trans.under (word hA g (D.unit 0) e)
    (wordCoev hA he g η)) ((wordEv hA he g).after (word hA g (D.unit 0) e)) p
  refine (congrArg (mapFun (valueFun (hA i) h)) e₁).trans ((map_mul _ _ _).trans (Eq.trans ?_
    (Cells.cross_comp_left D _ _ _).symm))
  have h₁ := (cell_wordEv_nat hA he g (X := (g, _)) (Y := (g, _)) ((A i).freeHom g
    (((D.left (D.unit 0)).map _ _).obj (ModuleHom.app p e))) h).trans ((A i).cell_freeNat g _ h g)
  have h₂ : tensorLeft D ((A i).obj h g) (tensorLeft D (D.unit 0) (mapFun (valueFun (hA o) e)
      (Cells.cell ((wordCoev hA he g η).nat p).hom))) =
        Cells.cross D (((D.left ((A i).obj h g)).map _ _).obj η)
          (((D.left (D.unit 0)).map _ _).obj (ModuleHom.app p e)) := by
    rw [cell_wordCoev_nat, he.obj, Cells.tensorLeft_unit, Cells.tensorLeft_unit,
      Cells.tensorLeft_cross]
    exact cross_of_arr _ (leftArr_unit D _).symm
  refine congrArg₂ (· * ·) ((Cells.mapFun_left (valueFun (hA i) h) _ _).trans ?_)
    ((Cells.mapFun_right (valueFun (hA i) h) _ _).trans ?_)
  · refine (DFunLike.congr_fun (left_of_arr ?_) _).trans (congrArg (left _) h₁)
    refine (congrArg (mapArr (valueFun (hA i) h)) (arr_under_wordCoev hA he X)).trans ?_
    exact (congrArg (leftArr D ((A i).obj h g)) ((A i).arr_unitHom η _)).trans
      (leftArr_rightArr D _ _ _)
  · refine (DFunLike.congr_fun (right_of_arr ?_) _).trans (congrArg (right _) ((congrArg
      (mapFun (valueFun (hA i) h)) (ActedFamily.Trans.cell_underNat (word hA g (D.unit 0) e)
        (wordCoev hA he g η) p)).trans h₂))
    refine (congrArg (mapArr (valueFun (hA i) h)) (arr_wordEv hA he g _)).trans ?_
    exact (A i).arr_action _ h g

/-- The second zigzag is trivial. -/
theorem nonempty_wordZigzag_iso (hη : (A i).IsRightUnit η ρ) :
    Nonempty (wordZigzag hA he g η ≅ ActedFamily.Trans.id _) := by
  let s (X : modules (hA o)) := D.tensor (D.unit 0) ((A o).value X e)
  let θ (X : modules (hA o)) : (wordZigzag hA he g η).app X ≅ 𝟙 ((word hA g (D.unit 0) e).obj X) :=
    castIso (B := modules (hA i)) ((A i).unitIso hη (hA i) (s X)) (arr_wordZigzag hA he X).symm rfl
  have hθ (X : modules (hA o)) (h : G i) : mapFun (valueFun (hA i) h) (Cells.cell (θ X).hom) =
      tensorRight D (s X) (Cells.cell (ρ h).hom) :=
    (congrArg (mapFun (valueFun (hA i) h)) (cell_of_cell (cell_castIso_hom _ _ _))).trans
      ((A i).cell_unitApp hη (s X) h)
  refine ⟨ActedFamily.Trans.isoMk θ (fun {X Y} p => ?_) fun r X => ?_⟩
  · refine square_ext (hA i) _ (θ X).hom (θ Y).hom ((wordZigzag hA he g η).nat p).hom _ fun h => ?_
    let u : s X ⟶ s Y := ((D.left (D.unit 0)).map _ _).obj (ModuleHom.app p e)
    have e₁ := Cells.cross_natural_left D (ρ h).hom u
    have e₂ : Cells.cross D (ρ h).cod u = 1 :=
      (cross_of_arr_left (hη.cod h) u).trans (Cells.cross_id_left D ((A i).obj h g) u)
    have e₃ : Cells.cross D (ρ h).dom u = Cells.cross D
        (((D.left ((A i).obj h g)).map _ _).obj η ≫ (A i).mulHom h g g) u :=
      cross_of_arr_left ((hη.dom h).trans ((congrArg (hcomp _) (arr_castArr _ _ _).symm).trans
        (arr_comp_eq _ _).symm)) u
    rw [e₂, e₃] at e₁
    refine (congrArg₂ (· * ·) ?_ ?_).trans (e₁.trans (congrArg₂ (· * ·)
      (cell_wordZigzag_nat hA he p h).symm ?_))
    · exact (DFunLike.congr_fun (right_of_arr (congrArg (leftArr D · (arr u)) (hη.tgt h).symm))
        _).trans (congrArg (right _) (hθ X h))
    · exact (congrArg (mapFun (valueFun (hA i) h)) (ActedFamily.Trans.cell_id_nat p)).trans
        (map_one _)
    · exact (DFunLike.congr_fun (left_of_arr (congrArg (leftArr D · (arr u)) (hη.src h))) _).trans
        (congrArg (left _) (hθ Y h).symm)
  · have e₁ := (wordZigzag hA he g η).app_act r X
    have e₂ := (ActedFamily.Trans.id (word hA g (D.unit 0) e)).app_act r X
    have e₃ := (word hA g (D.unit 0) e).obj_act r X
    refine cell_congr_of_arr (hA := hA i) (κ := (θ (actObj (hA o) r X)).hom)
      (κ' := actMap r (θ X).hom) (arr_eq_of_heq e₃ e₃ e₁) (arr_eq_of_heq e₃ e₃ e₂) fun h => ?_
    exact (hθ (actObj (hA o) r X) h).trans ((congrArg (fun x : G i × D.hom 0 0 => tensorRight D x.2
      (Cells.cell (ρ h).hom)) e₃).trans ((Cells.tensorRight_tensor D (s X) r _).trans
        ((congrArg (tensorRight D r) (hθ X h).symm).trans (cell_actMap r _ h).symm)))

/-- The first zigzag of the evaluation and the coevaluation. -/
noncomputable def wordZigzagLeft (g : G i) (η : D.unit 0 ⟶ (A i).obj g g) :
    ActedFamily.Trans (word hA e (D.unit 0) g) (word hA e (D.unit 0) g) :=
  ((wordCoev hA he g η).after (word hA e (D.unit 0) g)).comp
    (ActedFamily.Trans.under (word hA e (D.unit 0) g) (wordEv hA he g))

/-- The values of the first zigzag are equivalences. -/
theorem isEquivalence_wordZigzagLeft (X : modules (hA i))
    (h : Nonempty ((A i).unitHom η ((A i).value X g) ≫ (A i).action X g g ≅ 𝟙 ((A i).value X g))) :
    Bicategory.IsEquivalence ((wordZigzagLeft hA he g η).app X) := by
  have e₁ : arr ((wordZigzagLeft hA he g η).app X) = mapArr (freeFun e (hA o))
      (arr ((A i).unitHom η ((A i).value X g) ≫ (A i).action X g g)) := by
    have e₂ (s : D.hom 0 0) : D.tensor ((A o).obj e e) (D.tensor (D.unit 0) s) = s := by
      rw [he.obj, D.unit_tensor, D.unit_tensor]
    refine (arr_comp_eq (B := modules (hA o)) _ _).trans (Eq.trans ?_ ((congrArg arr
      ((freeFun e (hA o)).map_comp _ _)).trans (arr_comp_eq (B := modules (hA o)) _ _)).symm)
    refine congrArg₂ hcomp ((arr_wordCoev hA he g η _).trans (congrArg (mapArr (freeFun e (hA o)))
      ((congrArg (rightArr D · (arr η)) (e₂ _)).trans ((A i).arr_unitHom η _).symm))) ?_
    exact (congrArg (mapArr (wordFun (hA i) (hA o) e (D.unit 0) g)) (arr_wordEv hA he g X)).trans
      (congrArg (mapArr (freeFun e (hA o))) (leftArr_unit D (arr ((A i).action X g g))))
  have e₂ : ArrowClasses.cls ((wordZigzagLeft hA he g η).app X) = 1 :=
    (cls_of_arr e₁).trans ((congrArg (ArrowClasses.map (freeFun e (hA o)))
      ((ArrowClasses.cls_eq_iff.2 h).trans (ArrowClasses.cls_id _))).trans (map_one _))
  exact ArrowClasses.isEquivalence_of_cls (g := 𝟙 _) (by rw [e₂, ArrowClasses.cls_id, mul_one])
    (by rw [e₂, ArrowClasses.cls_id, mul_one])

end

variable (hG : ∀ i, Nonempty (G i)) (hs : ∀ i, (A i).IsSplit)

/-- A word as an object of the linear Gray category. -/
def wordObject (g : G i) (r : D.hom 0 0) (h : G j) : (wordGray hA hG hs).hom i j :=
  ⟨word hA g r h, .word g r h⟩

variable (he : (A o).IsTrivial e)

include he in
/-- **The free left modules** at `g` have the values at `g` as dual. -/
theorem isEvaluation_word (g : G i) :
    IsEvaluation (wordGray hA hG hs) (wordObject hA hG hs e (D.unit 0) g)
      (wordObject hA hG hs g (D.unit 0) e)
      (arr (B := (wordGray hA hG hs).hom i i) (a := wordObject hA hG hs g _ g)
        (b := (wordGray hA hG hs).unit i) (evalTrans hA g (tensor_wordObject_eq he))) := by
  obtain ⟨η, ρ, hη, hη'⟩ := (hA i).exists_isRightUnit g
  let B := wordGray hA hG hs
  let x : B.hom o i := wordObject hA hG hs e (D.unit 0) g
  let y : B.hom i o := wordObject hA hG hs g (D.unit 0) e
  let ev : B.tensor y x ⟶ B.unit i := wordEv hA he g
  let coev : B.unit o ⟶ B.tensor x y := wordCoev hA he g η
  have h₁ : ArrowClasses.tensorLeft B y (ArrowClasses.cls coev) *
      ArrowClasses.tensorRight B y (ArrowClasses.cls ev) = 1 := by
    obtain ⟨θ⟩ := nonempty_wordZigzag_iso hA he hη
    exact (ArrowClasses.cls_comp (B := B.hom i o) (((B.left y).map _ _).obj coev)
      (((B.right y).map _ _).obj ev)).symm.trans ((ArrowClasses.cls_eq_iff.2 ⟨θ⟩).trans
        (ArrowClasses.cls_id y))
  let T : x ⟶ x := wordZigzagLeft hA he g η
  have hT : ArrowClasses.cls T = ArrowClasses.tensorRight B x (ArrowClasses.cls coev) *
      ArrowClasses.tensorLeft B x (ArrowClasses.cls ev) :=
    ArrowClasses.cls_comp (B := B.hom o i) (((B.right x).map _ _).obj coev)
      (((B.left x).map _ _).obj ev)
  have h₂ : ArrowClasses.cls T = 1 := by
    have h₃ := ArrowClasses.comparison_mul_comparison ev coev ev coev h₁
    rw [← hT, ← ArrowClasses.cls_comp] at h₃
    obtain ⟨θ⟩ := ArrowClasses.cls_eq_iff.1 h₃
    obtain ⟨θ'⟩ := ActedFamily.nonempty_iso_id T
      (fun X => isEquivalence_wordZigzagLeft hA he X (hη' X)) θ
    exact (ArrowClasses.cls_eq_iff.2 ⟨θ'⟩).trans (ArrowClasses.cls_id x)
  refine ⟨ev, coev, ?_, ArrowClasses.cls_eq_iff.1 ?_, ArrowClasses.cls_eq_iff.1 ?_⟩
  · exact ActedFamily.Trans.arr_rename _ _ _ (words hA hG hs) _ _ _ _
  · simp only [ArrowClasses.cls_comp, ArrowClasses.cls_eqToHom, one_mul, mul_one,
      ← ArrowClasses.map_cls, ArrowClasses.cls_id]
    exact hT.symm.trans h₂
  · simp only [ArrowClasses.cls_comp, ArrowClasses.cls_eqToHom, one_mul, mul_one,
      ← ArrowClasses.map_cls, ArrowClasses.cls_id]
    exact h₁

include he in
/-- The free left modules at an element are not zero. -/
theorem not_isZero_wordObject (g : G i) (h : ¬ IsZero (𝟙 ((A i).obj g g))) :
    ¬ IsZero (𝟙 (wordObject hA hG hs g (D.unit 0) e)) := fun h' => h <| by
  let F : LinearTwoFun ((wordGray hA hG hs).hom i o) (D.hom 0 0)
      (fun U => (A i).value (U.1.obj (e, D.unit 0)) g) :=
    (ActedFamily.FunctorClass.evaluation (P := words hA hG hs) (e, D.unit 0)).comp
      (valueFun (hA i) g)
  have := (F.linear (wordObject hA hG hs g (D.unit 0) e) (wordObject hA hG hs g (D.unit 0) e)).1
  have h₁ := (F.map _ _).map_isZero h'
  rw [F.map_id] at h₁
  have e₁ : D.tensor ((A i).obj g g) (D.tensor (D.unit 0) (D.tensor ((A o).obj e e) (D.unit 0))) =
      (A i).obj g g := by
    rw [tensor_wordObject_eq he, D.tensor_unit]
  exact e₁ ▸ h₁

/-- The free left modules at the elements, as frames. -/
noncomputable def wordFrame (h : ∀ g, ¬ IsZero (𝟙 ((A i).obj g g))) (g : G i) :
    Frame (wordGray hA hG hs) i o :=
  ⟨(wordObject hA hG hs g (D.unit 0) e, wordObject hA hG hs e (D.unit 0) g, _),
    isEvaluation_word hA hG hs he g, not_isZero_wordObject hA hG hs he g (h g)⟩

end Algebroid

end FurtherProofs.MultifusionClassification
