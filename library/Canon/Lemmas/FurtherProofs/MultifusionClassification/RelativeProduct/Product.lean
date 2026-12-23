/-
The relative tensor product of two linear Gray categories over a multifusion category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Pairs
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.InterchangeWords

/-!
# The relative tensor product

Let `X` and `D` be linear Gray categories with central functors of a braided multifusion category
`E`.  Their relative tensor product has pairs of objects and pairs of 1-morphisms, and its
2-morphisms are pure tensors up to moving morphisms of `E` from one factor to the other.

* `interchange`: the interchange of pairs of 1-morphisms.
* `relativeProduct`: the relative tensor product.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open GrayCategories (arr cell_eq_iff)
open scoped MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j l m : ι}

/-- The interchange of pairs. -/
noncomputable def interchange {P P' : (homCore X D i j).toTwoCat}
    {Q Q' : (homCore X D j l).toTwoCat} (p : P ⟶ P') (q : Q ⟶ Q') :
    ((tensorRight i Q).map P P').obj p ≫ ((tensorLeft P' l).map Q Q').obj q ≅
      ((tensorLeft P l).map Q Q').obj q ≫ ((tensorRight i Q').map P P').obj p :=
  pairIso (X.toGrayCat.interchange (PairHom.fst p) (PairHom.fst q))
    (D.toGrayCat.interchange (PairHom.snd p) (PairHom.snd q))

theorem isPair_interchange {P P' : (homCore X D i j).toTwoCat} {Q Q' : (homCore X D j l).toTwoCat}
    (p : P ⟶ P') (q : Q ⟶ Q') :
    IsPair (interchange p q).hom (cross X.toGrayCat (PairHom.fst p) (PairHom.fst q))
      (cross D.toGrayCat (PairHom.snd p) (PairHom.snd q)) := isPair_pairIso _ _

section

variable {O P Q S T : (homCore X D i j).toTwoCat} {x x' : Cells (X.toGrayCat.hom i j)}
  {y y' : Cells (D.toGrayCat.hom i j)}

theorem isPair_associator (p : P ⟶ Q) (q : Q ⟶ S) (r : S ⟶ T) :
    IsPair (Bicategory.associator p q r).hom 1 1 :=
  isPair_eqToHom (Bicategory.Strict.assoc p q r)

theorem isPair_associator_inv (p : P ⟶ Q) (q : Q ⟶ S) (r : S ⟶ T) :
    IsPair (Bicategory.associator p q r).inv 1 1 :=
  isPair_eqToHom (Bicategory.Strict.assoc p q r).symm

theorem IsPair.eq_of {p q : P ⟶ Q} {u v : p ⟶ q} (h : IsPair u x y) (h' : IsPair v x' y')
    (hx : x = x') (hy : y = y') : u = v := h.eq (h'.congr hx.symm hy.symm)

end

theorem left_interchange (c : (homCore X D i j).toTwoCat) {P P' : (homCore X D j l).toTwoCat}
    {Q Q' : (homCore X D l m).toTwoCat} (p : P ⟶ P') (q : Q ⟶ Q') :
    ((tensorLeft c m).map _ _).map (interchange p q).hom ≍
      (interchange (((tensorLeft c l).map P P').obj p) q).hom :=
  (cell_eq_iff.1 ((congrArg GrayCategories.cell (map_ofPair _ _ _ _)).trans (cell_ofPair_congr
    (GrayCategories.cell_left_interchange X.toGrayCat (Pair.fst c) (PairHom.fst p) (PairHom.fst q))
    (GrayCategories.cell_left_interchange D.toGrayCat (Pair.snd c) (PairHom.snd p)
      (PairHom.snd q))))).2.2.2.2

theorem right_interchange (c : (homCore X D l m).toTwoCat) {P P' : (homCore X D i j).toTwoCat}
    {Q Q' : (homCore X D j l).toTwoCat} (p : P ⟶ P') (q : Q ⟶ Q') :
    ((tensorRight i c).map _ _).map (interchange p q).hom ≍
      (interchange p (((tensorRight j c).map Q Q').obj q)).hom :=
  (cell_eq_iff.1 ((congrArg GrayCategories.cell (map_ofPair _ _ _ _)).trans (cell_ofPair_congr
    (GrayCategories.cell_right_interchange X.toGrayCat (Pair.fst c) (PairHom.fst p) (PairHom.fst q))
    (GrayCategories.cell_right_interchange D.toGrayCat (Pair.snd c) (PairHom.snd p)
      (PairHom.snd q))))).2.2.2.2

theorem middle_interchange (c : (homCore X D j l).toTwoCat) {P P' : (homCore X D i j).toTwoCat}
    {Q Q' : (homCore X D l m).toTwoCat} (p : P ⟶ P') (q : Q ⟶ Q') :
    (interchange (((tensorRight i c).map P P').obj p) q).hom ≍
      (interchange p (((tensorLeft c m).map Q Q').obj q)).hom :=
  (cell_eq_iff.1 (cell_ofPair_congr
    (GrayCategories.cell_middle_interchange X.toGrayCat (Pair.fst c) (PairHom.fst p)
      (PairHom.fst q))
    (GrayCategories.cell_middle_interchange D.toGrayCat (Pair.snd c) (PairHom.snd p)
      (PairHom.snd q)))).2.2.2.2

theorem IsTensor.eq_of {P Q : (homCore X D i j).toTwoCat} {p q : P ⟶ Q} {u v : p ⟶ q} {e : E}
    {x x' : Cells (X.toGrayCat.hom i j)} {y y' : Cells (D.toGrayCat.hom i j)}
    (h : IsTensor u e x y) (h' : IsTensor v e x' y') (hx : x = x') (hy : y = y') : u = v :=
  h.eq (h'.congr hx.symm hy.symm)

section

variable {P P' : (homCore X D i j).toTwoCat} {p p' : P ⟶ P'} {η : p ⟶ p'} {e : E}
  {x : Cells (X.toGrayCat.hom i j)} {y : Cells (D.toGrayCat.hom i j)}

theorem IsTensor.tensorRight (h : IsTensor η e x y) (Q : (homCore X D j l).toTwoCat) :
    IsTensor (((tensorRight i Q).map P P').map η) e (Cells.tensorRight X.toGrayCat (Pair.fst Q) x)
      (Cells.tensorRight D.toGrayCat (Pair.snd Q) y) := by
  refine (h.map (EquivariantFun.tensorRight X i (Pair.fst Q))
    (EquivariantFun.tensorRight D i (Pair.snd Q))).congr ?_ ?_
  · rw [EquivariantFun.cell_tensorRight_iso, map_one, mul_one]
    rfl
  · rw [EquivariantFun.cell_tensorRight_iso_inv, map_one, one_mul]
    rfl

theorem IsTensor.tensorLeft (h : IsTensor η e x y) (Q : (homCore X D l i).toTwoCat) :
    IsTensor (((tensorLeft Q j).map P P').map η) e
      (Cells.tensorLeft X.toGrayCat (Pair.fst Q) x *
        left (((X.toGrayCat.left (Pair.fst Q)).map _ _).obj (PairHom.fst p'))
          (cell (passLeft X e (Pair.fst Q) (Pair.fst P')).hom))
      (right (((D.toGrayCat.left (Pair.snd Q)).map _ _).obj (PairHom.snd p))
          (cell (passLeft D e (Pair.snd Q) (Pair.snd P)).inv) *
        Cells.tensorLeft D.toGrayCat (Pair.snd Q) y) :=
  h.map (EquivariantFun.tensorLeft X (Pair.fst Q) j) (EquivariantFun.tensorLeft D (Pair.snd Q) j)

end

theorem interchange_natural_left {P P' : (homCore X D i j).toTwoCat}
    {Q Q' : (homCore X D j l).toTwoCat} {p p' : P ⟶ P'} (η : p ⟶ p') (q : Q ⟶ Q') :
    (((tensorRight i Q).map P P').map η ▷ ((tensorLeft P' l).map Q Q').obj q) ≫
        (interchange p' q).hom =
      (interchange p q).hom ≫
        (((tensorLeft P l).map Q Q').obj q ◁ ((tensorRight i Q').map P P').map η) := by
  obtain ⟨e, _, _, h⟩ := exists_isTensor η
  have h₁ := ((h.tensorRight Q).whiskerRight _).comp (isPair_interchange p' q)
  have h₂ := (isPair_interchange p q).comp_tensor ((h.tensorRight Q').whiskerLeft
    (((tensorLeft P l).map Q Q').obj q))
  obtain ⟨a, b, -, rfl, rfl⟩ := h
  exact h₁.eq_of h₂ (interchange_left_fst X a (PairHom.fst q))
    (interchange_left_snd D b (PairHom.snd q))

theorem interchange_natural_right {P P' : (homCore X D i j).toTwoCat}
    {Q Q' : (homCore X D j l).toTwoCat} (p : P ⟶ P') {q q' : Q ⟶ Q'} (θ : q ⟶ q') :
    (((tensorRight i Q).map P P').obj p ◁ ((tensorLeft P' l).map Q Q').map θ) ≫
        (interchange p q').hom =
      (interchange p q).hom ≫
        (((tensorLeft P l).map Q Q').map θ ▷ ((tensorRight i Q').map P P').obj p) := by
  obtain ⟨e, _, _, h⟩ := exists_isTensor θ
  have h₁ := ((h.tensorLeft P').whiskerLeft (((tensorRight i Q).map P P').obj p)).comp
    (isPair_interchange p q')
  have h₂ := (isPair_interchange p q).comp_tensor ((h.tensorLeft P).whiskerRight
    (((tensorRight i Q').map P P').obj p))
  obtain ⟨a, b, -, rfl, rfl⟩ := h
  exact h₁.eq_of h₂ (interchange_right_fst X (PairHom.fst p) a)
    (interchange_right_snd D (PairHom.snd p) b)

variable (X D) in
/-- The relative tensor product. -/
noncomputable def relativeProduct : LinearGrayCat.{w, u} k ι where
  hom i j := (homCore X D i j).toTwoCat
  unit i := Pair.unit X D i
  tensor := tensor
  tensor_assoc _ _ _ := Pair.ext' (X.toGrayCat.tensor_assoc _ _ _) (D.toGrayCat.tensor_assoc _ _ _)
  unit_tensor _ := Pair.ext' (X.toGrayCat.unit_tensor _) (D.toGrayCat.unit_tensor _)
  tensor_unit _ := Pair.ext' (X.toGrayCat.tensor_unit _) (D.toGrayCat.tensor_unit _)
  left P := tensorLeft P _
  right Q := tensorRight _ Q
  left_unit := tensorLeft_unit
  right_unit := tensorRight_unit
  left_tensor := tensorLeft_tensor
  right_tensor := tensorRight_tensor
  left_right := tensorLeft_tensorRight
  interchange := interchange
  interchange_natural_left := interchange_natural_left
  interchange_natural_right := interchange_natural_right
  interchange_comp_left f f' g := by
    refine IsPair.eq_of (isPair_interchange _ _) ((isPair_eqToHom _).comp
      ((isPair_associator _ _ _).comp (((isPair_interchange f' g).whiskerLeft _).comp
        ((isPair_associator_inv _ _ _).comp (((isPair_interchange f g).whiskerRight _).comp
          ((isPair_associator _ _ _).comp (isPair_eqToHom _))))))) ?_ ?_
    · simp only [one_mul, mul_one]
      exact cross_comp_left X.toGrayCat (PairHom.fst f) (PairHom.fst f') (PairHom.fst g)
    · simp only [one_mul, mul_one]
      exact cross_comp_left D.toGrayCat (PairHom.snd f) (PairHom.snd f') (PairHom.snd g)
  interchange_comp_right f g g' := by
    refine IsPair.eq_of (isPair_interchange _ _) ((isPair_eqToHom _).comp
      ((isPair_associator_inv _ _ _).comp (((isPair_interchange f g).whiskerRight _).comp
        ((isPair_associator _ _ _).comp (((isPair_interchange f g').whiskerLeft _).comp
          ((isPair_associator_inv _ _ _).comp (isPair_eqToHom _))))))) ?_ ?_
    · simp only [one_mul, mul_one]
      exact cross_comp_right X.toGrayCat (PairHom.fst f) (PairHom.fst g) (PairHom.fst g')
    · simp only [one_mul, mul_one]
      exact cross_comp_right D.toGrayCat (PairHom.snd f) (PairHom.snd g) (PairHom.snd g')
  left_interchange := left_interchange
  right_interchange := right_interchange
  middle_interchange := middle_interchange

end FurtherProofs.RelativeProduct
