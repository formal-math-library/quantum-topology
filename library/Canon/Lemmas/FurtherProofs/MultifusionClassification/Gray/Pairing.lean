import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.ArrowClasses
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Values
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.BoxWords

/-!
# Pairing with an evaluation

If `ev : y ⊗ x ⟶ 1` is the evaluation of a dual pair, the 1-morphisms `w ⟶ y` are the 1-morphisms
`w ⊗ x ⟶ 1`, by composition with `ev` (`isEquivalence_toPairing`).

## Main definitions

* `toPairing ev w`: composition with `ev`.
* `boxPairing G ev f w`: the same along a 1-morphism to `x`.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.CoherentSections

open Cells
open GrayCategories (arr arr_comp)

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j : ι}
  {x : D.hom i j} {y : D.hom j i} (ev : D.tensor y x ⟶ D.unit j)
  (coev : D.unit i ⟶ D.tensor x y) (w : D.hom j i)

/-- 1-morphisms to `y` as 1-morphisms from the product with `x` to the unit. -/
def toPairing : (w ⟶ y) ⥤ (D.tensor w x ⟶ D.unit j) :=
  (D.right x).map w y ⋙ postcomp _ ev

/-- 1-morphisms from the product with `x` to the unit as 1-morphisms to `y`. -/
def ofPairing : (D.tensor w x ⟶ D.unit j) ⥤ (w ⟶ y) :=
  (D.right y).map _ _ ⋙ postcomp _ (eqToHom (D.unit_tensor y)) ⋙
    precomp _ (eqToHom (D.tensor_unit w).symm ≫ ((D.left w).map _ _).obj coev ≫
      eqToHom (D.tensor_assoc w x y).symm)

theorem arr_toPairing (m : w ⟶ y) :
    arr ((toPairing ev w).obj m) = arr (((D.right x).map w y).obj m) * arr ev :=
  arr_comp _ _

theorem arr_ofPairing (n : D.tensor w x ⟶ D.unit j) :
    arr ((ofPairing coev w).obj n) =
      arr (((D.left w).map _ _).obj coev) * arr (((D.right y).map _ _).obj n) :=
  (arr_comp _ _).trans (congrArg₂ _ ((arr_eqToHom_comp _ _).trans (arr_comp_eqToHom _ _))
    (arr_comp_eqToHom _ _))

theorem cell_toPairing {m m' : w ⟶ y} (α : m ⟶ m') :
    cell ((toPairing ev w).map α) = right ev (tensorRight D x (cell α)) :=
  (right_cell _ _).symm

theorem cell_ofPairing {n n' : D.tensor w x ⟶ D.unit j} (β : n ⟶ n') :
    cell ((ofPairing coev w).map β) =
      left (((D.left w).map _ _).obj coev) (tensorRight D y (cell β)) := by
  refine (left_cell _ _).symm.trans ?_
  rw [left_eqToHom_comp, left_comp_eqToHom]
  refine congrArg _ ((right_cell _ _).symm.trans ?_)
  exact right_eqToHom_cell _ _

theorem tensorRight_right {a b c : D.hom i j} (g : b ⟶ c) {l : ι} (z : D.hom j l) {f f' : a ⟶ b}
    (η : f ⟶ f') : tensorRight D z (right g (cell η)) =
      right (((D.right z).map _ _).obj g) (tensorRight D z (cell η)) :=
  mapFun_right _ _ _

section

variable {ev coev w}

/-- A 1-morphism to `y` is regained from its pairing. -/
def unitIsoApp (z : ((D.left y).map _ _).obj coev ≫
      eqToHom (D.tensor_assoc y x y).symm ≫ ((D.right y).map _ _).obj ev ≅
        eqToHom ((D.tensor_unit y).trans (D.unit_tensor y).symm)) (m : w ⟶ y) :
    (ofPairing coev w).obj ((toPairing ev w).obj m) ≅ m :=
  castIso (a' := D.tensor w (D.unit i)) (b' := D.tensor (D.unit j) y)
    (by
      rw [arr_ofPairing, toPairing, arr_comp, arr_comp, arr_eqToHom_comp,
        GrayCategories.horiz_assoc]
      exact congrArg _ ((GrayCategories.arr_right_comp _ _ _ _).trans (congrArg₂ _
        (GrayCategories.arr_right_tensor D x y m) rfl)))
    ((arr_comp_eqToHom _ _).trans (arr_right_unit D m)).symm
    (whiskerRightIso (D.interchange m coev).symm (eqToHom (D.tensor_assoc y x y).symm ≫
      ((D.right y).map _ _).obj ev) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ z)

theorem cell_unitIsoApp (z : ((D.left y).map _ _).obj coev ≫
      eqToHom (D.tensor_assoc y x y).symm ≫ ((D.right y).map _ _).obj ev ≅
        eqToHom ((D.tensor_unit y).trans (D.unit_tensor y).symm)) (m : w ⟶ y) :
    cell (unitIsoApp z m).hom =
      right (((D.right y).map _ _).obj ev) (crossInv D m coev) * left m (cell z.hom) := by
  rw [unitIsoApp, cell_castIso, ← left_arr (arr_right_unit D m), left_cell, crossInv,
    ← right_eqToHom_comp (D.tensor_assoc y x y).symm, right_cell, Iso.trans_hom, Iso.trans_hom,
    cell_comp, cell_comp, cell_associator_hom, one_mul]
  rfl

end

/-- 1-morphisms to `y` are regained from their pairings. -/
def unitIso (z : ((D.left y).map _ _).obj coev ≫
      eqToHom (D.tensor_assoc y x y).symm ≫ ((D.right y).map _ _).obj ev ≅
        eqToHom ((D.tensor_unit y).trans (D.unit_tensor y).symm)) :
    toPairing ev w ⋙ ofPairing coev w ≅ 𝟭 (w ⟶ y) :=
  NatIso.ofComponents (unitIsoApp z) fun {m m'} α => by
    refine cell_injective ?_
    have h := congrArg (right (((D.right y).map _ _).obj ev)) (crossInv_natural_left D α coev)
    have h' := exchange (((D.right (D.unit i)).map _ _).map α) z.hom
    have h₁ : cell (((D.right (D.unit i)).map _ _).map α) = cell α := tensorRight_unit D (cell α)
    rw [left_arr (arr_right_unit D m), left_arr (arr_right_unit D m'), right_eqToHom_cell,
      right_comp_apply, right_eqToHom_comp, h₁] at h'
    rw [cell_comp, cell_comp]
    change cell ((ofPairing coev w).map ((toPairing ev w).map α)) * cell (unitIsoApp z m').hom =
      cell (unitIsoApp z m).hom * cell α
    rw [cell_unitIsoApp, cell_unitIsoApp, cell_ofPairing, cell_toPairing, mul_assoc, h',
      ← mul_assoc, ← mul_assoc]
    refine congrArg (· * left m' (cell z.hom)) ?_
    rw [tensorRight_unit, map_mul, map_mul, tensorRight_tensor, ← left_right_apply] at h
    rw [← h]
    refine congrArg (· * _) (congrArg _ ?_)
    exact tensorRight_right ev y _

section

variable {ev coev w}

theorem arr_map_congr {B C : LinearTwoCat.{w, u} k} {F : B → C} (Φ : LinearTwoFun B C F)
    {a b a' b' : B} {f : a ⟶ b} {f' : a' ⟶ b'} (h : arr f = arr f') :
    arr ((Φ.map a b).obj f) = arr ((Φ.map a' b').obj f') := by
  obtain ⟨rfl, rfl, h, -⟩ := GrayCategories.cell_eq_iff.1 h
  rw [eq_of_heq h]

theorem arr_left_eqToHom {l : ι} (w : D.hom l i) {a b : D.hom i j} (h : a = b) :
    arr (((D.left w).map _ _).obj (eqToHom h)) = arr (𝟙 (D.tensor w b)) := by
  subst h; exact congrArg arr ((D.left w).map_id a)

/-- A 1-morphism from a product with `x` is regained from its 1-morphism to `y`. -/
def counitIsoApp (z : ((D.right x).map _ _).obj coev ≫
      eqToHom (D.tensor_assoc x y x) ≫ ((D.left x).map _ _).obj ev ≅
        eqToHom ((D.unit_tensor x).trans (D.tensor_unit x).symm)) (n : D.tensor w x ⟶ D.unit j) :
    (toPairing ev w).obj ((ofPairing coev w).obj n) ≅ n :=
  castIso (a' := D.tensor w (D.tensor (D.unit i) x)) (b' := D.tensor (D.unit j) (D.unit j))
    (g := n)
    (f' := ((D.left w).map _ _).obj (((D.right x).map _ _).obj coev) ≫
      eqToHom (by rw [D.tensor_assoc x y x, D.tensor_assoc w x]) ≫
      ((D.right (D.tensor y x)).map _ _).obj n ≫ ((D.left (D.unit j)).map _ _).obj ev)
    (g' := ((D.left w).map _ _).obj (eqToHom ((D.unit_tensor x).trans (D.tensor_unit x).symm)) ≫
      eqToHom (D.tensor_assoc w x (D.unit j)).symm ≫ ((D.right (D.unit j)).map _ _).obj n)
    (by
      have h : arr ((ofPairing coev w).obj n) = arr (((D.left w).map _ _).obj coev ≫
          eqToHom (D.tensor_assoc w x y).symm ≫ ((D.right y).map _ _).obj n) := by
        rw [arr_ofPairing, arr_comp, arr_eqToHom_comp]
      rw [arr_toPairing, arr_map_congr (D.right x) h, GrayCategories.arr_right_comp,
        arr_map_congr (D.right x) (arr_eqToHom_comp _ _), GrayCategories.arr_right_tensor,
        ← GrayCategories.arr_left_right, arr_comp, arr_eqToHom_comp, arr_comp, arr_left_unit,
        GrayCategories.horiz_assoc])
    (by
      rw [arr_comp, arr_left_eqToHom, arr_eqToHom_comp, arr_right_unit, ← D.tensor_assoc,
        D.tensor_unit, GrayCategories.arr_id_horiz])
    (whiskerLeftIso _ (whiskerLeftIso _ (D.interchange n ev)) ≪≫
      castIso (f' := ((D.left w).map _ _).obj (((D.right x).map _ _).obj coev ≫
          eqToHom (D.tensor_assoc x y x) ≫ ((D.left x).map _ _).obj ev) ≫
          eqToHom (D.tensor_assoc w x (D.unit j)).symm ≫ ((D.right (D.unit j)).map _ _).obj n)
        (by
          rw [arr_comp, arr_eqToHom_comp, arr_comp, arr_comp, arr_eqToHom_comp,
            GrayCategories.arr_left_comp, arr_map_congr (D.left w) (arr_eqToHom_comp _ _),
            GrayCategories.arr_left_tensor, GrayCategories.horiz_assoc]) rfl
        (whiskerRightIso (((D.left w).map _ _).mapIso z) _))

theorem cell_counitIsoApp (z : ((D.right x).map _ _).obj coev ≫
      eqToHom (D.tensor_assoc x y x) ≫ ((D.left x).map _ _).obj ev ≅
        eqToHom ((D.unit_tensor x).trans (D.tensor_unit x).symm)) (n : D.tensor w x ⟶ D.unit j) :
    cell (counitIsoApp z n).hom =
      left (((D.left w).map _ _).obj (((D.right x).map _ _).obj coev)) (cross D n ev) *
        right n (tensorLeft D w (cell z.hom)) := by
  rw [counitIsoApp, cell_castIso, Iso.trans_hom, cell_comp, cell_castIso, whiskerLeftIso_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom, ← left_cell, ← left_cell, ← right_cell,
    left_eqToHom_cell, right_eqToHom_comp, right_arr (arr_right_unit D n)]
  rfl

end

/-- 1-morphisms from a product with `x` are regained from their 1-morphisms to `y`. -/
def counitIso (z : ((D.right x).map _ _).obj coev ≫
      eqToHom (D.tensor_assoc x y x) ≫ ((D.left x).map _ _).obj ev ≅
        eqToHom ((D.unit_tensor x).trans (D.tensor_unit x).symm)) :
    ofPairing coev w ⋙ toPairing ev w ≅ 𝟭 (D.tensor w x ⟶ D.unit j) :=
  NatIso.ofComponents (counitIsoApp z) fun {n n'} β => by
    refine cell_injective ?_
    have h := congrArg (left (((D.left w).map _ _).obj (((D.right x).map _ _).obj coev)))
      (cross_natural_left D β ev)
    have h₁ : cell (eqToHom (D.tensor_assoc w x (D.unit j)).symm ◁
        ((D.right (D.unit j)).map _ _).map β) = cell β :=
      ((left_cell _ _).symm.trans (left_eqToHom_cell _ _)).trans (tensorRight_unit D (cell β))
    have h' := exchange (((D.left w).map _ _).map z.hom) (eqToHom (D.tensor_assoc w x
      (D.unit j)).symm ◁ ((D.right (D.unit j)).map _ _).map β)
    rw [left_arr (arr_left_eqToHom _ _), left_id_cell, right_eqToHom_comp, right_eqToHom_comp,
      right_arr (arr_right_unit D n), right_arr (arr_right_unit D n'), h₁, ← mapFun_cell] at h'
    rw [cell_comp, cell_comp]
    change cell ((toPairing ev w).map ((ofPairing coev w).map β)) * cell (counitIsoApp z n').hom =
      cell (counitIsoApp z n).hom * cell β
    have h₂ : arr (((D.left w).map _ _).obj (((D.right x).map _ _).obj coev ≫
        eqToHom (D.tensor_assoc x y x) ≫ ((D.left x).map _ _).obj ev)) =
          arr (((D.left w).map _ _).obj (((D.right x).map _ _).obj coev) ≫
            eqToHom (by rw [D.tensor_assoc x y x, D.tensor_assoc w x]) ≫
              ((D.left (D.tensor w x)).map _ _).obj ev) := by
      rw [arr_comp, arr_eqToHom_comp, GrayCategories.arr_left_comp,
        arr_map_congr (D.left w) (arr_eqToHom_comp _ _), GrayCategories.arr_left_tensor]
    have h₃ : tensorRight D x (left (((D.left w).map _ _).obj coev) (tensorRight D y (cell β))) =
        left (((D.left w).map _ _).obj (((D.right x).map _ _).obj coev))
          (tensorRight D (D.tensor y x) (cell β)) := by
      rw [tensorRight_tensor, left_arr (GrayCategories.arr_left_right D w x coev)]
      exact GrayWords.mapFun_left_of_eq (D.right x) (D.tensor_assoc w x y) _
        (((D.right y).map _ _).map β)
    rw [left_arr h₂, left_comp_apply, left_eqToHom_comp] at h'
    rw [map_mul, map_mul, tensorRight_unit, right_arr (arr_left_unit D ev)] at h
    rw [cell_counitIsoApp, cell_counitIsoApp, cell_toPairing, cell_ofPairing, mul_assoc, h₃,
      ← h', ← mul_assoc, ← mul_assoc, ← h, left_right_apply]

variable {ev coev}

/-- The 1-morphisms to the dual of an object are those from the products with it to the unit. -/
theorem isEquivalence_toPairing (h : ArrowClasses.IsDual ev coev) :
    (toPairing ev w).IsEquivalence := by
  obtain ⟨h₁, h₂⟩ := h
  have e₁ : Nonempty (((D.right x).map _ _).obj coev ≫
      eqToHom (D.tensor_assoc x y x) ≫ ((D.left x).map _ _).obj ev ≅
        eqToHom ((D.unit_tensor x).trans (D.tensor_unit x).symm)) := by
    rw [← ArrowClasses.cls_eq_iff]
    simpa only [ArrowClasses.cls_comp, ArrowClasses.cls_eqToHom, one_mul, ArrowClasses.map_cls]
      using h₁
  have e₂ : Nonempty (((D.left y).map _ _).obj coev ≫
      eqToHom (D.tensor_assoc y x y).symm ≫ ((D.right y).map _ _).obj ev ≅
        eqToHom ((D.tensor_unit y).trans (D.unit_tensor y).symm)) := by
    rw [← ArrowClasses.cls_eq_iff]
    simpa only [ArrowClasses.cls_comp, ArrowClasses.cls_eqToHom, one_mul, ArrowClasses.map_cls]
      using h₂
  exact (CategoryTheory.Equivalence.mk _ _ (unitIso ev coev w e₂.some).symm
    (counitIso ev coev w e₁.some)).isEquivalence_functor

section Box

variable (G : GrayCategories.GrayBox.{w, u} k ι) {x x' : G.hom i j} {y : G.hom j i}

/-- 1-morphisms to `y` as 1-morphisms to the unit, along a 1-morphism to `x`. -/
def boxPairing (ev : G.tensor y x ⟶ G.unit j) (f : x' ⟶ x) (w : G.hom j i) :
    (w ⟶ y) ⥤ (G.tensor w x' ⟶ G.unit j) where
  obj m := G.box m f ≫ ev
  map α := G.map α (𝟙 f) ▷ ev
  map_id m := by rw [G.map_id, id_whiskerRight]
  map_comp α β := by rw [← comp_whiskerRight, ← G.map_comp, Category.comp_id]

/-- The pairing along a 1-morphism to `x` is a composite. -/
def boxPairingIso (ev : G.tensor y x ⟶ G.unit j) (f : x' ⟶ x) (w : G.hom j i) :
    boxPairing G ev (𝟙 x) w ⋙ precomp _ (G.box (𝟙 w) f) ≅ boxPairing G ev f w :=
  have e (m : w ⟶ y) : G.box (𝟙 w ≫ m) (f ≫ 𝟙 x) = G.box m f := by
    rw [Bicategory.Strict.id_comp, Bicategory.Strict.comp_id]
  NatIso.ofComponents (fun m => (α_ _ _ _).symm ≪≫ whiskerRightIso (G.comp (𝟙 w) f m (𝟙 x) ≪≫
      eqToIso (e m)) ev) fun {m m'} α => by
    have h := boxComp_left G (𝟙 w) f _ _ α (𝟙 (𝟙 x))
    have h₁ : cell (G.map (𝟙 w ◁ α) (f ◁ 𝟙 (𝟙 x))) = cell (G.map α (𝟙 f)) := by
      rw [cell_map, cell_map, whiskerLeft_id, cell_id, cell_id, map_one, map_one, mul_one, mul_one,
        ← left_cell, left_id_cell, boxRight_arr G (g' := f) (by rw [Bicategory.Strict.comp_id])]
    rw [h₁, boxComp, boxComp, left_cell] at h
    have h₂ : G.box (𝟙 w) f ◁ G.map α (𝟙 (𝟙 x)) ≫ (G.comp (𝟙 w) f m' (𝟙 x)).hom ≫
        eqToHom (e m') = (G.comp (𝟙 w) f m (𝟙 x)).hom ≫ eqToHom (e m) ≫ G.map α (𝟙 f) := by
      refine cell_injective ?_
      simpa only [cell_comp, cell_eqToHom, mul_one, one_mul] using h
    change G.box (𝟙 w) f ◁ (G.map α (𝟙 (𝟙 x)) ▷ ev) ≫ (α_ _ _ _).inv ≫
      ((G.comp (𝟙 w) f m' (𝟙 x)).hom ≫ eqToHom (e m')) ▷ ev = ((α_ _ _ _).inv ≫
        ((G.comp (𝟙 w) f m (𝟙 x)).hom ≫ eqToHom (e m)) ▷ ev) ≫ G.map α (𝟙 f) ▷ ev
    simpa using congrArg (fun t => (α_ _ _ _).inv ≫ t ▷ ev) h₂

/-- The pairing along an equivalence to `x` is an equivalence. -/
theorem isEquivalence_boxPairing {ev : G.tensor y x ⟶ G.unit j} {coev : G.unit i ⟶ G.tensor x y}
    (h : ArrowClasses.IsDual (D := G.toGrayCat) ev coev) {f : x' ⟶ x}
    (hf : Bicategory.IsEquivalence f) (w : G.hom j i) : (boxPairing G ev f w).IsEquivalence := by
  have h₁ : (boxPairing G ev (𝟙 x) w).IsEquivalence :=
    isEquivalence_toPairing (D := G.toGrayCat) w h
  have := isEquivalence_precomp (isEquivalence_box G (Bicategory.isEquivalence_id w) hf) (G.unit j)
  exact Functor.isEquivalence_of_iso (boxPairingIso G ev f w)

end Box

end FurtherProofs.CoherentSections
