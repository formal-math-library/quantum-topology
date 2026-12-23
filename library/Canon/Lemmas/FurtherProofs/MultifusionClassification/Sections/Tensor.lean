import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Gray
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Squares
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Transport

/-!
# Products of coherent sections

The two sides of the coherence equation of a product of two families of objects with comparisons,
over a diagram of linear Gray categories, are products of those of the factors
(`GrayDiagram.preTensor_left`, `GrayDiagram.preTensor_right`).

## Main definitions

* `GrayDiagram.preTensor`: the product of two families of objects with comparisons.
* `GrayDiagram.tensor`: the product of two coherent sections of a diagram of linear Gray categories.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells TwoDiagram
open GrayCategories (GrayBox arr arr_comp cell_eq_iff)

variable {k : Type w} [Field k] {P : Type u} [SmallCategory P] {ι : Type}

namespace GrayDiagram

variable {D : GrayDiagram.{w, u} k P ι} {i j l : ι}

theorem arr_box_congr (G : GrayBox.{w, u} k ι) {x x' a a' : G.hom i j} {y y' b b' : G.hom j l}
    {f : x ⟶ x'} {g : y ⟶ y'} {f' : a ⟶ a'} {g' : b ⟶ b'} (hf : arr f = arr f')
    (hg : arr g = arr g') : arr (G.box f g) = arr (G.box f' g') := by
  rw [G.arr_box, G.arr_box]
  exact G.map_congr hf hg

/-- The product of two families with comparisons. -/
@[reducible]
def preTensor (x : PreSection (D.hom i j)) (y : PreSection (D.hom j l)) :
    PreSection (D.hom i l) where
  obj p := (D.box p).tensor (x.obj p) (y.obj p)
  map {_ q} u := eqToHom ((D.map u).obj_tensor _ _) ≫ (D.box q).box (x.map u) (y.map u)
  comp {_ q r} u v := castIso (f' := (D.box r).box ((D.hom i j).act v (x.map u))
      ((D.hom j l).act v (y.map u)) ≫ (D.box r).box (x.map v) (y.map v))
    (by rw [arr_comp, arr_eqToHom_comp, arr_comp, ← arr_act_box,
      arr_act_congr _ v (arr_eqToHom_comp _ _)])
    (by rw [arr_eqToHom_comp, arr_eqToHom_comp]
        exact arr_box_congr _ (arr_eqToHom_comp _ _).symm (arr_eqToHom_comp _ _).symm)
    (boxTriangleIso (D.box r) (x.comp u v) (y.comp u v))

theorem cell_preTensor_comp (x : PreSection (D.hom i j)) (y : PreSection (D.hom j l)) {p q r : P}
    (u : p ⟶ q) (v : q ⟶ r) : cell ((preTensor x y).comp u v).hom =
      boxTriangle (D.box r) (x.comp u v).hom (y.comp u v).hom := by
  rw [cell_castIso, cell_boxTriangleIso]

theorem cell_act₂_preTensor_comp (x : PreSection (D.hom i j)) (y : PreSection (D.hom j l))
    {p q r s : P} (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s) :
    cell ((D.hom i l).act₂ w ((preTensor x y).comp u v).hom) =
      boxComp (D.box s) ((D.hom i j).act w ((D.hom i j).act v (x.map u)))
          ((D.hom j l).act w ((D.hom j l).act v (y.map u))) ((D.hom i j).act w (x.map v))
          ((D.hom j l).act w (y.map v)) *
        cell ((D.box s).map ((D.hom i j).act₂ w (x.comp u v).hom)
          ((D.hom j l).act₂ w (y.comp u v).hom)) := by
  rw [← cell_act₂_comp, ← cell_of_cell (cell_act₂_map D w _ _), ← cell_comp, ← act₂_comp]
  exact cell_of_cell (cell_act₂_congr _ w (castIso_heq _ _ _))

/-- The comparison of the products of three comparisons. -/
noncomputable def tripleComp (x : PreSection (D.hom i j)) (y : PreSection (D.hom j l)) {p q r s : P}
    (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s) : Cells ((D.box s).hom i l) :=
  left ((D.box s).box ((D.hom i j).act w ((D.hom i j).act v (x.map u)))
        ((D.hom j l).act w ((D.hom j l).act v (y.map u))))
      (boxComp (D.box s) ((D.hom i j).act w (x.map v)) ((D.hom j l).act w (y.map v)) (x.map w)
        (y.map w)) *
    boxComp (D.box s) ((D.hom i j).act w ((D.hom i j).act v (x.map u)))
      ((D.hom j l).act w ((D.hom j l).act v (y.map u)))
      ((D.hom i j).act w (x.map v) ≫ x.map w) ((D.hom j l).act w (y.map v) ≫ y.map w)

/-- One side of the associativity of a product. -/
theorem preTensor_left (x : PreSection (D.hom i j)) (y : PreSection (D.hom j l)) {p q r s : P}
    (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s) :
    right ((preTensor x y).map w) (cell ((D.hom i l).act₂ w ((preTensor x y).comp u v).hom)) *
        cell ((preTensor x y).comp (u ≫ v) w).hom =
      tripleComp x y u v w *
        (boxRight (D.box s) ((D.hom j l).act w ((D.hom j l).act v (y.map u)) ≫
            (D.hom j l).act w (y.map v) ≫ y.map w)
          (right (x.map w) (cell ((D.hom i j).act₂ w (x.comp u v).hom)) *
            cell (x.comp (u ≫ v) w).hom) *
        boxLeft (D.box s) (x.map (u ≫ v ≫ w))
          (right (y.map w) (cell ((D.hom j l).act₂ w (y.comp u v).hom)) *
            cell (y.comp (u ≫ v) w).hom)) := by
  have h₁ : boxComp (D.box s) ((D.hom i j).act w (x.map (u ≫ v)))
      ((D.hom j l).act w (y.map (u ≫ v))) (x.map w) (y.map w) = boxComp (D.box s)
        ((D.hom i j).act w (eqToHom ((D.hom i j).onObj_comp u v _).symm ≫ x.map (u ≫ v)))
        ((D.hom j l).act w (eqToHom ((D.hom j l).onObj_comp u v _).symm ≫ y.map (u ≫ v)))
        (x.map w) (y.map w) :=
    boxComp_arr _ (arr_act_congr _ w (arr_eqToHom_comp _ _).symm)
      (arr_act_congr _ w (arr_eqToHom_comp _ _).symm) rfl rfl
  have h₃ : boxComp (D.box s) ((D.hom i j).act w ((D.hom i j).act v (x.map u) ≫ x.map v))
      ((D.hom j l).act w ((D.hom j l).act v (y.map u) ≫ y.map v)) (x.map w) (y.map w) =
      boxComp (D.box s)
        ((D.hom i j).act w ((D.hom i j).act v (x.map u)) ≫ (D.hom i j).act w (x.map v))
        ((D.hom j l).act w ((D.hom j l).act v (y.map u)) ≫ (D.hom j l).act w (y.map v))
        (x.map w) (y.map w) := by rw [act_comp, act_comp]
  rw [right_eqToHom_comp, cell_preTensor_comp, cell_act₂_preTensor_comp, boxTriangle, map_mul, h₁,
    mul_assoc, ← mul_assoc (right _ (cell _)), boxComp_right, h₃, mul_assoc,
    ← mul_assoc (right _ _), boxComp_assoc, tripleComp]
  simp only [mul_assoc]
  congr 2
  rw [cell_map_mul]
  · rw [← right_cell, ← right_cell]
    congr 2
    · exact boxRight_arr _ (by
        rw [arr_comp, arr_comp, arr_comp, arr_act_comp, GrayCategories.horiz_assoc])
    · exact boxLeft_arr _ (by rw [arr_eqToHom_comp, Category.assoc])
  · rw [arr_comp, arr_act_congr _ w (arr_eqToHom_comp _ _), arr_comp]
  · rw [arr_comp, arr_act_congr _ w (arr_eqToHom_comp _ _), arr_comp]

/-- The other side of the associativity of a product. -/
theorem preTensor_right (x : PreSection (D.hom i j)) (y : PreSection (D.hom j l)) {p q r s : P}
    (u : p ⟶ q) (v : q ⟶ r) (w : r ⟶ s) :
    left ((D.hom i l).act w ((D.hom i l).act v ((preTensor x y).map u)))
          (cell ((preTensor x y).comp v w).hom) * cell ((preTensor x y).comp u (v ≫ w)).hom =
      tripleComp x y u v w *
        (boxRight (D.box s) ((D.hom j l).act w ((D.hom j l).act v (y.map u)) ≫
            (D.hom j l).act w (y.map v) ≫ y.map w)
          (left ((D.hom i j).act w ((D.hom i j).act v (x.map u))) (cell (x.comp v w).hom) *
            cell (x.comp u (v ≫ w)).hom) *
        boxLeft (D.box s) (x.map (u ≫ v ≫ w))
          (left ((D.hom j l).act w ((D.hom j l).act v (y.map u))) (cell (y.comp v w).hom) *
            cell (y.comp u (v ≫ w)).hom)) := by
  have h : arr ((D.hom i l).act w ((D.hom i l).act v ((preTensor x y).map u))) =
      arr ((D.box s).box ((D.hom i j).act w ((D.hom i j).act v (x.map u)))
        ((D.hom j l).act w ((D.hom j l).act v (y.map u)))) := by
    rw [← arr_act_box]
    exact arr_act_congr _ w
      ((arr_act_congr _ v (arr_eqToHom_comp _ _)).trans (arr_act_box D v _ _))
  have h₂ : boxComp (D.box s) ((D.hom i j).act (v ≫ w) (x.map u))
      ((D.hom j l).act (v ≫ w) (y.map u)) (x.map (v ≫ w)) (y.map (v ≫ w)) = boxComp (D.box s)
        ((D.hom i j).act w ((D.hom i j).act v (x.map u)))
        ((D.hom j l).act w ((D.hom j l).act v (y.map u)))
        (eqToHom ((D.hom i j).onObj_comp v w _).symm ≫ x.map (v ≫ w))
        (eqToHom ((D.hom j l).onObj_comp v w _).symm ≫ y.map (v ≫ w)) :=
    boxComp_arr _ (arr_act_act _ v w _) (arr_act_act _ v w _) (arr_eqToHom_comp _ _).symm
      (arr_eqToHom_comp _ _).symm
  rw [left_arr h, cell_preTensor_comp, cell_preTensor_comp, boxTriangle, boxTriangle, map_mul, h₂,
    mul_assoc, ← mul_assoc (left _ (cell _)), boxComp_left, tripleComp]
  simp only [mul_assoc]
  congr 2
  rw [cell_map_mul]
  · rw [← left_cell, ← left_cell]
    congr 2
    exact boxLeft_arr _ (by rw [arr_eqToHom_comp])
  · rw [arr_comp, arr_eqToHom_comp, arr_comp, arr_act_act]
  · rw [arr_comp, arr_eqToHom_comp, arr_comp, arr_act_act]

/-- Products of coherent comparisons are coherent. -/
theorem isCoherent_preTensor {x : PreSection (D.hom i j)} {y : PreSection (D.hom j l)}
    (hx : x.IsCoherent) (hy : y.IsCoherent) : (preTensor x y).IsCoherent := fun _ _ _ _ u v w => by
  rw [preTensor_left, preTensor_right, hx u v w, hy u v w]

/-- The product of two coherent sections. -/
@[reducible]
def tensor (x : (D.hom i j).Section) (y : (D.hom j l).Section) : (D.hom i l).Section where
  obj p := (D.box p).tensor (x.obj p) (y.obj p)
  map {_ q} u := eqToHom ((D.map u).obj_tensor _ _) ≫ (D.box q).box (x.map u) (y.map u)
  isEquivalence {_ q} u := (isEquivalence_eqToHom _).comp
    (isEquivalence_box (D.box q) (x.isEquivalence u) (y.isEquivalence u))
  comp {_ _ _} u v := (preTensor (.ofSection x) (.ofSection y)).comp u v
  assoc _ _ _ := isCoherent_preTensor (x := .ofSection x) (y := .ofSection y)
    (fun _ _ _ _ => x.assoc) (fun _ _ _ _ => y.assoc) _ _ _

theorem cell_tensor_comp (x : (D.hom i j).Section) (y : (D.hom j l).Section) {p q r : P}
    (u : p ⟶ q) (v : q ⟶ r) : cell ((tensor x y).comp u v).hom =
      boxTriangle (D.box r) (x.comp u v).hom (y.comp u v).hom :=
  cell_preTensor_comp _ _ u v

end GrayDiagram

end FurtherProofs.CoherentSections
