/-
Laws of the action of 1-morphisms on free left modules.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordEvaluations
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Frames.WordTransformations

/-!
# Laws of the action of 1-morphisms on free left modules

The 1-morphisms of a linear Gray monoid act on free left modules over an algebroid, on the right.
Their naturality respects 2-morphisms, composition and products with objects.

## Main results

* `Algebroid.cell_actSwap_natural`: the naturality respects 2-morphisms of the monoid.
* `Algebroid.cell_actSwap_map`: the naturality respects maps of homomorphisms.
* `Algebroid.cell_actSwap_comp_edge`: the naturality of a composite.
* `Algebroid.cell_actSwap_left`, `Algebroid.cell_actSwap_right`: the naturality of products.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open Cells (left right mapFun tensorLeft tensorRight)

namespace Algebroid

open ModuleHom

variable {k : Type w} [Field k] {D : LinearGrayCat.{w, u} k (Fin 1)} {G : Type u}
  {A : Algebroid D G} (hA : A.IsCoherent) {X Y : modules hA} {s t r : D.hom 0 0}

/-- The values of the naturality of the action of a 1-morphism, in words. -/
theorem mapFun_actSwap (φ : s ⟶ t) (b : X ⟶ Y) (g : G) :
    mapFun (valueFun hA g) (Cells.cell (actSwap hA φ b).hom) =
      Cells.cross D (ModuleHom.app b g) φ := cell_actSwap hA φ b g

/-- The naturality of the action of a 1-morphism does not depend on the names of the ends. -/
theorem cell_actSwap_congr {s' t' : D.hom 0 0} {X' Y' : modules hA} {φ : s ⟶ t} {φ' : s' ⟶ t'}
    {p : X ⟶ Y} {p' : X' ⟶ Y'} (h : arr φ = arr φ') (h' : arr p = arr p') :
    Cells.cell (actSwap hA φ p).hom = Cells.cell (actSwap hA φ' p').hom := by
  cases h
  cases h'
  rfl

/-- The naturality of the action of a 1-morphism respects its 2-morphisms. -/
theorem cell_actSwap_natural {φ ψ : s ⟶ t} (α : φ ⟶ ψ) (b : X ⟶ Y) :
    left (((actFun hA s).map X Y).obj b) (Cells.cell (B := modules hA)
        (freeMap Y.1 (((D.left Y.2).map s t).map α))) * Cells.cell (actSwap hA ψ b).hom =
      Cells.cell (actSwap hA φ b).hom * right (((actFun hA t).map X Y).obj b)
        (Cells.cell (B := modules hA) (freeMap X.1 (((D.left X.2).map s t).map α))) := by
  let κ (Z : modules hA) : actEdge hA φ Z ⟶ actEdge hA ψ Z :=
    freeMap Z.1 (((D.left Z.2).map s t).map α)
  have e (Z : modules hA) (g : G) : mapFun (valueFun hA g) (Cells.cell (κ Z)) =
      tensorLeft D (A.value Z g) (Cells.cell α) :=
    (Cells.tensorLeft_tensor D (A.obj g Z.1) Z.2 (Cells.cell α)).symm
  have h : ((actFun hA s).map X Y).obj b ◁ κ Y ≫ (actSwap hA ψ b).hom =
      (actSwap hA φ b).hom ≫ κ X ▷ ((actFun hA t).map X Y).obj b := by
    refine ext_valueFun hA fun g => ?_
    rw [Cells.cell_comp, Cells.cell_comp, ← Cells.left_cell, ← Cells.right_cell, map_mul, map_mul,
      Cells.mapFun_left, Cells.mapFun_right, mapFun_actSwap, mapFun_actSwap]
    refine Eq.trans ?_ ((Cells.cross_natural_right D (ModuleHom.app b g) α).trans ?_)
    · exact congrArg (· * _) ((congrArg _ (e Y g)).trans
        (DFunLike.congr_fun (left_of_arr (arr_actApp s b g)) _))
    · exact congrArg (_ * ·) ((DFunLike.congr_fun (right_of_arr (arr_actApp t b g).symm) _).trans
        (congrArg _ (e X g).symm))
  have h' := congrArg Cells.cell h
  rwa [Cells.cell_comp, Cells.cell_comp, ← Cells.left_cell, ← Cells.right_cell] at h'

/-- The naturality of the action of a composite. -/
theorem cell_actSwap_comp_edge (φ : r ⟶ s) (ψ : s ⟶ t) (b : X ⟶ Y) :
    Cells.cell (actSwap hA (φ ≫ ψ) b).hom =
      right (actEdge hA ψ Y) (Cells.cell (actSwap hA φ b).hom) *
        left (actEdge hA φ X) (Cells.cell (actSwap hA ψ b).hom) := by
  have h₁ (Z : modules hA) : actEdge hA (φ ≫ ψ) Z = actEdge hA φ Z ≫ actEdge hA ψ Z :=
    (congrArg (A.freeHom Z.1) ((D.left Z.2).map_comp φ ψ)).trans (freeHom_comp Z.1 _ _)
  have e : Cells.cell (eqToHom ((congrArg (((actFun hA r).map X Y).obj b ≫ ·) (h₁ Y)).trans
      (Strict.assoc _ _ _).symm) ≫ (actSwap hA φ b).hom ▷ actEdge hA ψ Y ≫
        eqToHom (Strict.assoc _ _ _) ≫ actEdge hA φ X ◁ (actSwap hA ψ b).hom ≫
          eqToHom ((Strict.assoc _ _ _).symm.trans
            (congrArg (· ≫ ((actFun hA t).map X Y).obj b) (h₁ X).symm))) =
      right (actEdge hA ψ Y) (Cells.cell (actSwap hA φ b).hom) *
        left (actEdge hA φ X) (Cells.cell (actSwap hA ψ b).hom) := by
    simp only [Cells.cell_comp, Cells.cell_eqToHom, one_mul, mul_one, ← Cells.left_cell,
      ← Cells.right_cell]
  rw [← e]
  refine congrArg _ (ext_valueFun hA fun g => ?_)
  rw [e, map_mul, Cells.mapFun_left, Cells.mapFun_right, mapFun_actSwap]
  refine (Cells.cross_comp_right D (ModuleHom.app b g) φ ψ).trans (congrArg₂ (· * ·) ?_ ?_)
  · exact (DFunLike.congr_fun (right_of_arr (arr_actEdge hA ψ Y g).symm) _).trans
      (congrArg _ (cell_actSwap hA φ b g).symm)
  · exact (DFunLike.congr_fun (left_of_arr (arr_actEdge hA φ X g).symm) _).trans
      (congrArg _ (cell_actSwap hA ψ b g).symm)

/-- Products with two objects on the right, with their ends. -/
theorem arr_act_tensor (r s : D.hom 0 0) (b : X ⟶ Y) :
    arr (((actFun hA (D.tensor r s)).map X Y).obj b) =
      arr (((actFun hA s).map _ _).obj (((actFun hA r).map X Y).obj b)) := by
  refine arr_eq_of_heq (congrArg (Prod.mk X.1) (D.tensor_assoc _ _ _).symm)
    (congrArg (Prod.mk Y.1) (D.tensor_assoc _ _ _).symm) (ModuleHom.heq_of_arr
      (congrArg (Prod.mk X.1) (D.tensor_assoc _ _ _).symm)
      (congrArg (Prod.mk Y.1) (D.tensor_assoc _ _ _).symm) (fun g => ?_) fun g h => ?_)
  · exact (arr_actApp _ b g).trans ((rightArr_rightArr D r s _).symm.trans
      ((congrArg (rightArr D s) (arr_actApp r b g).symm).trans (arr_actApp s (act r b) g).symm))
  · exact (cell_actNat _ b g h).trans ((Cells.tensorRight_tensor D r s _).trans
      ((congrArg (tensorRight D s) (cell_actNat r b g h).symm).trans
        (cell_actNat s (act r b) g h).symm))

/-- Products with the unit on the right, with their ends. -/
theorem arr_act_unit (b : X ⟶ Y) : arr (((actFun hA (D.unit 0)).map X Y).obj b) = arr b := by
  have e (Z : modules hA) : actObj hA (D.unit 0) Z = Z := congrArg (Prod.mk Z.1) (D.tensor_unit _)
  refine arr_eq_of_heq (e X) (e Y) (ModuleHom.heq_of_arr (e X) (e Y) (fun g => ?_) fun g h => ?_)
  · exact (arr_actApp _ b g).trans (rightArr_unit D _)
  · exact (cell_actNat _ b g h).trans (Cells.tensorRight_unit D _)

/-- Products of maps with the unit on the right. -/
theorem cell_act_unit {b b' : X ⟶ Y} (κ : b ⟶ b') :
    mapFun (actFun hA (D.unit 0)) (Cells.cell κ) = Cells.cell κ :=
  cell_congr_of_arr (κ := ((actFun hA (D.unit 0)).map X Y).map κ) (arr_act_unit hA b)
    (arr_act_unit hA b') fun g => (cell_actMap _ κ g).trans (Cells.tensorRight_unit D _)

/-- Products of maps with two objects on the right. -/
theorem actFun_tensor (r s : D.hom 0 0) (x : Cells (modules hA)) :
    mapFun (actFun hA (D.tensor r s)) x = mapFun (actFun hA s) (mapFun (actFun hA r) x) := by
  refine DFunLike.congr_fun (f := mapFun (actFun hA (D.tensor r s)))
    (g := (mapFun (actFun hA s)).comp (mapFun (actFun hA r)))
      (Cells.hom_ext fun {X Y p q} κ => ?_) x
  refine cell_congr_of_arr (κ' := ((actFun hA s).map _ _).map (((actFun hA r).map X Y).map κ))
    (arr_act_tensor hA r s p) (arr_act_tensor hA r s q) fun g => ?_
  exact (cell_actMap _ κ g).trans ((Cells.tensorRight_tensor D r s _).trans
    ((congrArg (tensorRight D s) (cell_actMap r κ g).symm).trans
      (cell_actMap s (actMap r κ) g).symm))

/-- The naturality of the action of a product with an object on the right. -/
theorem cell_actSwap_right (φ : s ⟶ t) (r : D.hom 0 0) (b : X ⟶ Y) :
    Cells.cell (actSwap hA (((D.right r).map s t).obj φ) b).hom =
      mapFun (actFun hA r) (Cells.cell (actSwap hA φ b).hom) := by
  have e (Z : modules hA) : arr (actEdge hA (((D.right r).map s t).obj φ) Z) =
      arr (((actFun hA r).map _ _).obj (actEdge hA φ Z)) :=
    (congrArg (mapArr (freeFun Z.1 hA)) (leftArr_rightArr D Z.2 r (arr φ))).trans
      (congrArg (arr (B := modules hA)) (act_freeHom Z.1 r (((D.left Z.2).map s t).obj φ)).symm)
  refine cell_congr_of_arr (κ' := ((actFun hA r).map _ _).map (actSwap hA φ b).hom) ?_ ?_
    fun g => ?_
  · exact (arr_comp (arr_act_tensor hA s r b) (e Y)).trans
      (congrArg arr ((actFun hA r).map_comp _ _).symm)
  · exact (arr_comp (e X) (arr_act_tensor hA t r b)).trans
      (congrArg arr ((actFun hA r).map_comp _ _).symm)
  · exact (cell_actSwap hA _ b g).trans ((Cells.tensorRight_cross D r _ φ).symm.trans
      ((congrArg (tensorRight D r) (cell_actSwap hA φ b g).symm).trans
        (cell_actMap r (actSwap hA φ b).hom g).symm))

/-- The naturality of the action of a product with an object on the left. -/
theorem cell_actSwap_left (φ : s ⟶ t) (r : D.hom 0 0) (b : X ⟶ Y) :
    Cells.cell (actSwap hA (((D.left r).map s t).obj φ) b).hom =
      Cells.cell (actSwap hA φ (((actFun hA r).map X Y).obj b)).hom := by
  have e (Z : modules hA) : arr (actEdge hA (((D.left r).map s t).obj φ) Z) =
      arr (actEdge hA φ (actObj hA r Z)) :=
    congrArg (mapArr (freeFun Z.1 hA)) (leftArr_leftArr D Z.2 r (arr φ))
  refine cell_congr_of_arr (arr_comp (arr_act_tensor hA r s b) (e Y))
    (arr_comp (e X) (arr_act_tensor hA r t b)) fun g => ?_
  exact (cell_actSwap hA _ b g).trans (((Cells.cross_middle D r _ φ).symm.trans
    (cross_of_arr_left (arr_actApp r b g).symm φ)).trans
      (cell_actSwap hA φ (((actFun hA r).map X Y).obj b) g).symm)

/-- The naturality of the action of a 1-morphism respects maps of homomorphisms. -/
theorem cell_actSwap_map (φ : s ⟶ t) {b b' : X ⟶ Y} (κ : b ⟶ b') :
    right (actEdge hA φ Y) (mapFun (actFun hA s) (Cells.cell κ)) *
        Cells.cell (actSwap hA φ b').hom =
      Cells.cell (actSwap hA φ b).hom *
        left (actEdge hA φ X) (mapFun (actFun hA t) (Cells.cell κ)) := by
  have h : (((actFun hA s).map X Y).map κ) ▷ actEdge hA φ Y ≫ (actSwap hA φ b').hom =
      (actSwap hA φ b).hom ≫ actEdge hA φ X ◁ ((actFun hA t).map X Y).map κ := by
    refine ext_valueFun hA fun g => ?_
    rw [Cells.cell_comp, Cells.cell_comp, ← Cells.left_cell, ← Cells.right_cell, map_mul, map_mul,
      Cells.mapFun_left, Cells.mapFun_right, mapFun_actSwap, mapFun_actSwap]
    refine Eq.trans ?_ ((Cells.cross_natural_left D (component κ g) φ).trans ?_)
    · exact congrArg (· * _) ((congrArg _ (cell_actMap s κ g)).trans
        (DFunLike.congr_fun (right_of_arr (arr_actEdge hA φ Y g)) _))
    · exact congrArg (_ * ·) ((DFunLike.congr_fun (left_of_arr (arr_actEdge hA φ X g).symm) _).trans
        (congrArg _ (cell_actMap t κ g).symm))
  have h' := congrArg Cells.cell h
  rwa [Cells.cell_comp, Cells.cell_comp, ← Cells.left_cell, ← Cells.right_cell] at h'

end Algebroid

end FurtherProofs.MultifusionClassification
