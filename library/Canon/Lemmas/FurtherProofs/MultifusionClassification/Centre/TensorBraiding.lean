/-
Half-braidings past tensor products.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Generated
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.ActionWords

/-!
# Half-braidings past tensor products

Let endomorphisms of the units of a linear Gray category have natural half-braidings with all
objects.  The half-braidings are compatible with tensor products if they are at generating objects.

* `FurtherProofs.CentralExtension.tensorBraiding`: the half-braiding past a tensor product given
  by the half-braidings past the factors.
* `FurtherProofs.CentralExtension.hom_eq_tensorBraiding`: compatibility with tensor products.
-/

universe w u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.CentralExtension

open Cells ShortProofs.HigherFusion.WittBimodule

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j l : ι}
  {z : ∀ i, D.EndUnit i}
  (γ : ∀ {i j : ι} (x : D.hom i j), (D.actRight x).obj (z i) ≅ (D.actLeft x).obj (z j))

/-- The half-braiding past a tensor product given by the half-braidings past the factors. -/
def tensorBraiding (x : D.hom i j) (y : D.hom j l) :
    (D.actRight (D.tensor x y)).obj (z i) ⟶ (D.actLeft (D.tensor x y)).obj (z l) :=
  eqToHom (D.actRight_tensor x y _) ≫ ((D.right y).map x x).map (γ x).hom ≫
    eqToHom (D.act_middle x y _) ≫ ((D.left x).map y y).map (γ y).hom ≫
      eqToHom (D.actLeft_tensor x y _).symm

/-- The word of the half-braiding past a tensor product. -/
theorem cell_tensorBraiding (x : D.hom i j) (y : D.hom j l) : cell (tensorBraiding γ x y) =
    tensorRight D y (cell (γ x).hom) * tensorLeft D x (cell (γ y).hom) := by
  simp only [tensorBraiding, cell_comp, cell_eqToHom, one_mul, mul_one, mapFun_cell]

variable (hγ : ∀ {i j : ι} {x y : D.hom i j} (f : x ⟶ y),
  LegsComm (D.swapRight (z i) f) (D.swapLeft (z j) f) (γ x).hom (γ y).hom)

include hγ

/-- Half-braidings are natural, as words. -/
theorem right_halfBraiding {x y : D.hom i j} (f : x ⟶ y) :
    right f (cell (γ x).hom) * crossInv D f (z j) = cross D (z i) f * left f (cell (γ y).hom) := by
  rw [← cell_swapLeft, ← cell_swapRight]
  exact legsComm_iff.1 (hγ f)

/-- The half-braiding past a tensor product is natural in the first factor. -/
theorem legsComm_tensorBraiding_left {x x' : D.hom i j} (f : x ⟶ x') (y : D.hom j l) :
    LegsComm (D.swapRight (z i) (((D.right y).map x x').obj f))
      (D.swapLeft (z l) (((D.right y).map x x').obj f)) (tensorBraiding γ x y)
        (tensorBraiding γ x' y) := by
  have h := congrArg (tensorRight D y) (right_halfBraiding γ hγ f)
  have h' := crossInv_natural_right D f (γ y).hom
  rw [map_mul, map_mul, mapFun_right, mapFun_left, ← mapFun_cell, ← mapFun_cell,
    tensorRight_cross] at h
  rw [crossInv_actLeft, crossInv_actRight] at h'
  rw [legsComm_iff, cell_swapLeft, cell_swapRight, cell_tensorBraiding, cell_tensorBraiding,
    map_mul, map_mul, mul_assoc, h', ← mul_assoc, h, mul_assoc]

/-- The half-braiding past a tensor product is natural in the second factor. -/
theorem legsComm_tensorBraiding_right (x : D.hom i j) {y y' : D.hom j l} (g : y ⟶ y') :
    LegsComm (D.swapRight (z i) (((D.left x).map y y').obj g))
      (D.swapLeft (z l) (((D.left x).map y y').obj g)) (tensorBraiding γ x y)
        (tensorBraiding γ x y') := by
  have h := congrArg (tensorLeft D x) (right_halfBraiding γ hγ g)
  have h' := cross_natural_left D (γ x).hom g
  rw [map_mul, map_mul, mapFun_right, mapFun_left, ← mapFun_cell, ← mapFun_cell,
    tensorLeft_crossInv] at h
  rw [cross_actLeft, cross_actRight] at h'
  rw [legsComm_iff, cell_swapLeft, cell_swapRight, cell_tensorBraiding, cell_tensorBraiding,
    map_mul, map_mul, mul_assoc, h, ← mul_assoc, h', mul_assoc]

variable {α : ι → ι → Type*} {q : ∀ {i j : ι}, α i j → D.hom i j}
  (hq : ∀ i j : ι, (D.hom i j).Generates (q : α i j → D.hom i j))

include hq in
/-- Natural half-braidings are compatible with tensor products if they are at generating objects. -/
theorem hom_eq_tensorBraiding (h : ∀ {i j l : ι} (a : α i j) (b : α j l),
    (γ (D.tensor (q a) (q b))).hom = tensorBraiding γ (q a) (q b)) (x : D.hom i j)
    (y : D.hom j l) : (γ (D.tensor x y)).hom = tensorBraiding γ x y := by
  have h' (b : α j l) : (γ (D.tensor x (q b))).hom = tensorBraiding γ x (q b) := by
    refine MultifusionClassification.eq_of_isCondensate_map (D.right (q b)) (hq i j x) fun a f => ?_
    refine (cancel_mono (D.swapLeft (z l) _).hom).1 ((hγ _).trans (Eq.trans ?_
      (legsComm_tensorBraiding_left γ hγ f (q b)).symm))
    rw [h]
  refine MultifusionClassification.eq_of_isCondensate_map (D.left x) (hq j l y) fun b g => ?_
  refine (cancel_mono (D.swapLeft (z l) _).hom).1 ((hγ _).trans (Eq.trans ?_
    (legsComm_tensorBraiding_right γ hγ x g).symm))
  rw [h']

end FurtherProofs.CentralExtension
