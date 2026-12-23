/-
Naturality of interchanges with coefficients.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Equivariant
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.ObjectWords

/-!
# Interchanges with coefficients

The interchanges of a linear Gray category over a braided category are natural for 2-morphisms with
coefficients.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat

variable {k : Type w} [Field k] {ι : Type} {E : Type u₁} [Category.{v₁} E] [Preadditive E]
  [Linear k E] [MonoidalCategory E] [BraidedCategory E] (X : CentralCat.{w, u} k ι E) {i j l m : ι}
  {x x' : X.toGrayCat.hom i j} {y y' : X.toGrayCat.hom j l} {e : E}

theorem cross_act (x : X.toGrayCat.hom i j) (e : E) (g : y ⟶ y') :
    cross X.toGrayCat (act X x e) g =
      cell (pass X e (((X.toGrayCat.left x).map y y').obj g)).hom := by
  rw [cell_pass, ← cross_middle]
  exact cross_castEnd_left _ _ _

/-- The interchange is natural with coefficients in the first factor. -/
theorem interchange_left_fst {f f' : x ⟶ x'} (a : f ⟶ f' ≫ act X x' e) (g : y ⟶ y') :
    right (((X.toGrayCat.left x').map y y').obj g) (tensorRight X.toGrayCat y (cell a)) *
        left (((X.toGrayCat.right y).map x x').obj f')
          (cell (pass X e (((X.toGrayCat.left x').map y y').obj g)).hom) *
        right (act X (X.toGrayCat.tensor x' y') e) (cross X.toGrayCat f' g) =
      cross X.toGrayCat f g *
        left (((X.toGrayCat.left x).map y y').obj g) (tensorRight X.toGrayCat y' (cell a)) := by
  rw [← cross_natural_left, cross_comp_left, cross_act, right_act_tensor, mul_assoc]

/-- The interchange is natural with coefficients in the second factor. -/
theorem interchange_left_snd {f f' : x ⟶ x'} (b : act X x e ≫ f ⟶ f') (g : y ⟶ y') :
    right (((X.toGrayCat.left x').map y y').obj g) (tensorRight X.toGrayCat y (cell b)) *
        cross X.toGrayCat f' g =
      left (act X (X.toGrayCat.tensor x y) e) (cross X.toGrayCat f g) *
        (right (((X.toGrayCat.right y').map x x').obj f)
          (cell (pass X e (((X.toGrayCat.left x).map y y').obj g)).hom) *
        left (((X.toGrayCat.left x).map y y').obj g) (tensorRight X.toGrayCat y' (cell b))) := by
  rw [cross_natural_left, cross_comp_left, cross_act, left_act_tensor, mul_assoc]

theorem half_natural (f : x ⟶ x') (e : E) :
    right f (half X e x) =
      cell (pass X e f).hom * left f (half X e x') * cross X.toGrayCat f (endo X e j) := by
  have h := congrArg cell (X.central.natural e f)
  have h' : cell (X.toGrayCat.swapLeft (endo X e j) f).hom =
      crossInv X.toGrayCat f (endo X e j) := cell_castSquare _ _ _ _
  rw [cell_comp, cell_comp, h'] at h
  rw [half, half, right_cell, left_cell]
  refine Eq.trans ?_ (congrArg (· * _) h)
  rw [mul_assoc, crossInv_mul_cross, mul_one]

theorem cell_passLeft_inv (e : E) (a : X.toGrayCat.hom i j) (b : X.toGrayCat.hom j l) :
    cell (passLeft X e a b).inv = tensorRight X.toGrayCat b (half X e a) :=
  left_inv_eq_right_inv (cell_inv_hom _) (by
    rw [cell_passLeft, ← map_mul]
    exact (congrArg _ (halfInv_mul_half X e a)).trans (map_one _))

theorem pass_half (f : x ⟶ x') (y : X.toGrayCat.hom j l) (e : E) :
    right (((X.toGrayCat.right y).map x x').obj f) (cell (passLeft X e x y).inv) =
      cell (pass X e (((X.toGrayCat.right y).map x x').obj f)).hom *
        left (((X.toGrayCat.right y).map x x').obj f) (cell (passLeft X e x' y).inv) *
        cross X.toGrayCat f (act X y e) := by
  have h := congrArg (tensorRight X.toGrayCat y) (half_natural X f e)
  have h₁ : tensorRight X.toGrayCat y (right f (half X e x)) = _ := mapFun_right _ _ _
  have h₂ : tensorRight X.toGrayCat y (left f (half X e x')) = _ := mapFun_left _ _ _
  rw [map_mul, map_mul, h₁, h₂, tensorRight_cross, tensorRight_pass] at h
  rw [cell_passLeft_inv, cell_passLeft_inv]
  exact h.trans (congrArg (_ * ·) (cross_castEnd _ _ _).symm)

private theorem eq_mul_mul {M : Type*} [Monoid M] {a a' c c' p p' q : M} (h : p' = q * a' * c)
    (hp : p * p' = 1) (ha : a' * a = 1) (hc : c * c' = 1) : a = c * p * q := by
  calc a = c * (p * p') * c' * a := by rw [hp, mul_one, hc, one_mul]
    _ = c * p * q * (a' * (c * c') * a) := by rw [h]; simp only [mul_assoc]
    _ = _ := by rw [hc, mul_one, ha, mul_one]

theorem half_pass (f : x ⟶ x') (y : X.toGrayCat.hom j l) (e : E) :
    left (((X.toGrayCat.right y).map x x').obj f) (cell (passLeft X e x' y).hom) =
      cross X.toGrayCat f (act X y e) *
        right (((X.toGrayCat.right y).map x x').obj f) (cell (passLeft X e x y).hom) *
        cell (pass X e (((X.toGrayCat.right y).map x x').obj f)).hom :=
  eq_mul_mul (pass_half X f y e) (by rw [← map_mul, cell_hom_inv, map_one])
    (by rw [← map_mul, cell_inv_hom, map_one]) (cross_mul_crossInv _ _ _)

/-- The interchange is natural with coefficients in the first factor. -/
theorem interchange_right_fst (f : x ⟶ x') {g g' : y ⟶ y'} (a : g ⟶ g' ≫ act X y' e) :
    left (((X.toGrayCat.right y).map x x').obj f) (tensorLeft X.toGrayCat x' (cell a) *
          left (((X.toGrayCat.left x').map y y').obj g') (cell (passLeft X e x' y').hom)) *
        right (act X (X.toGrayCat.tensor x' y') e) (cross X.toGrayCat f g') =
      cross X.toGrayCat f g *
        (right (((X.toGrayCat.right y').map x x').obj f) (tensorLeft X.toGrayCat x (cell a) *
            left (((X.toGrayCat.left x).map y y').obj g') (cell (passLeft X e x y').hom)) *
          left (((X.toGrayCat.left x).map y y').obj g')
            (cell (pass X e (((X.toGrayCat.right y').map x x').obj f)).hom)) := by
  have h₁ := cross_natural_right X.toGrayCat f a
  have h₂ := exchange (X.toGrayCat.interchange f g').hom (passLeft X e x' y').hom
  rw [left_comp_apply, left_comp_apply, half_pass] at h₂
  rw [cross_comp_right] at h₁
  rw [map_mul, map_mul, mul_assoc]
  refine (congrArg (_ * ·) h₂).trans ?_
  rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc (left _ _)]
  refine (congrArg (· * _ * _) h₁).trans ?_
  rw [← left_right_apply]
  simp only [mul_assoc]

/-- The interchange is natural with coefficients in the second factor. -/
theorem interchange_right_snd (f : x ⟶ x') {g g' : y ⟶ y'} (b : act X y e ≫ g ⟶ g') :
    right (((X.toGrayCat.left x').map y y').obj g)
          (cell (pass X e (((X.toGrayCat.right y).map x x').obj f)).hom) *
        left (((X.toGrayCat.right y).map x x').obj f)
          (right (((X.toGrayCat.left x').map y y').obj g) (cell (passLeft X e x' y).inv) *
            tensorLeft X.toGrayCat x' (cell b)) *
        cross X.toGrayCat f g' =
      left (act X (X.toGrayCat.tensor x y) e) (cross X.toGrayCat f g) *
        right (((X.toGrayCat.right y').map x x').obj f)
          (right (((X.toGrayCat.left x).map y y').obj g) (cell (passLeft X e x y).inv) *
            tensorLeft X.toGrayCat x (cell b)) := by
  have h₁ := cross_natural_right X.toGrayCat f b
  have h₂ := exchange (passLeft X e x y).inv (X.toGrayCat.interchange f g).hom
  rw [right_comp_apply, right_comp_apply, pass_half] at h₂
  rw [cross_comp_right] at h₁
  rw [map_mul, map_mul, ← mul_assoc (left (act X (X.toGrayCat.tensor x y) e) _)]
  refine Eq.trans ?_ (congrArg (· * _) h₂).symm
  rw [map_mul, map_mul, left_right_apply]
  simp only [mul_assoc] at h₁ ⊢
  rw [h₁]
  rfl

end FurtherProofs.RelativeProduct
