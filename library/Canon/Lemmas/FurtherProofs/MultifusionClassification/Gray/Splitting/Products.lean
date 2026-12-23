/-
The linear Gray category of splittings of separable monads.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Carry
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Core
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Image
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Splitting.Pairs

/-!
# The linear Gray category of splittings

The separable monads in a linear Gray category and the bimodules between them that are free on both
sides form a linear Gray category.

* `FurtherProofs.GrayCategories.Splitting.tensor`: products of separable monads.
* `FurtherProofs.GrayCategories.Splitting.grayCore D`: the linear Gray category of splittings.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories.Splitting

variable {k : Type w} [Field k] {ι : Type} {i j l m : ι} (D : GrayBox.{w, u} k ι)

/-- The product of two splittings. -/
abbrev tensor (P : Splitting (D.hom i j)) (Q : Splitting (D.hom j l)) : Splitting (D.hom i l) :=
  image (D.product i j l) (pair P Q)

/-- Products of splittings are associative. -/
theorem tensor_assoc (P : Splitting (D.hom i j)) (Q : Splitting (D.hom j l))
    (R : Splitting (D.hom l m)) : tensor D (tensor D P Q) R = tensor D P (tensor D Q R) :=
  ext_cell (D.map_assoc _ _ _) (D.gather_assoc P.sq_eq P.mul Q.sq_eq Q.mul R.sq_eq R.mul)

/-- The unit is a left unit. -/
theorem unit_tensor (P : Splitting (D.hom i j)) : tensor D (whole (D.unit i)) P = P :=
  ext_cell (D.unit_map (f := P.one) (f' := P.fn) P.unit) (D.unit_gather P.sq_eq P.mul)

/-- The unit is a right unit. -/
theorem tensor_unit (P : Splitting (D.hom i j)) : tensor D P (whole (D.unit j)) = P :=
  ext_cell (D.map_unit (f := P.one) (f' := P.fn) P.unit) (D.gather_unit P.sq_eq P.mul)

namespace Hom

variable {P P' P'' P''' : Splitting (D.hom i j)} {Q Q' Q'' Q''' : Splitting (D.hom j l)}
  {R R' R'' : Splitting (D.hom l m)}

/-- The product of two 1-morphisms of splittings. -/
abbrev box (F : Hom P P') (G : Hom Q Q') : Hom (tensor D P Q) (tensor D P' Q') :=
  image (D.product i j l) (pair F G)

/-- The product of two 2-morphisms of splittings. -/
def boxMap {F F' : Hom P P'} {G G' : Hom Q Q'} (θ : F ⟶ F') (κ : G ⟶ G') :
    box D F G ⟶ box D F' G' :=
  imageMap (D.product i j l) (pairMap θ κ)

/-- The cell of a product of maps of generators. -/
theorem cell_boxMap_of {F F' : Hom P P'} {G G' : Hom Q Q'} {θ : F ⟶ F'} {κ : G ⟶ G'}
    {f : F.head ⟶ F'.head} {g : G.head ⟶ G'.head} (h : cell θ.1 = cell f * arr P'.fn)
    (h' : cell κ.1 = cell g * arr Q'.fn) :
    cell (boxMap D θ κ).1 = cell (D.map f g) * arr (tensor D P' Q').fn := by
  refine cell_imageMap_of (D.product i j l) (θ := pairMap θ κ) (f := (f, g)) ?_
  simp only [cell_pair, pairs_horiz]
  exact congrArg₂ pairs h h'

/-- Products respect composition of 2-morphisms. -/
theorem boxMap_comp {F F' F'' : Hom P P'} {G G' G'' : Hom Q Q'} (α : F ⟶ F') (α' : F' ⟶ F'')
    (β : G ⟶ G') (β' : G' ⟶ G'') :
    boxMap D (α ≫ α') (β ≫ β') = boxMap D α β ≫ boxMap D α' β' :=
  imageMap_comp (D.product i j l) (pairMap α β) (pairMap α' β')

/-- The comparison of products with composition respects the isomorphisms. -/
theorem box_comp_iso (F : Hom P P') (G : Hom Q Q') (F' : Hom P' P'') (G' : Hom Q' Q'') :
    cell ((box D F G).comp (box D F' G')).iso.hom ++
        (cell (D.comp F.head G.head F'.head G'.head).hom * arr (tensor D P'' Q'').fn) =
      (arr (tensor D P Q).fn * cell (D.comp F.tail G.tail F'.tail G'.tail).hom) ++
        cell (box D (F.comp F') (G.comp G')).iso.hom := by
  have h := image_comp_iso (D.product i j l) (pair F G) (pair F' G')
  rw [pair_comp] at h
  exact h

/-- The comparison of products with composition. -/
def boxComp (F : Hom P P') (G : Hom Q Q') (F' : Hom P' P'') (G' : Hom Q' Q'') :
    (box D F G).comp (box D F' G') ≅ box D (F.comp F') (G.comp G') :=
  plainIso (D.comp F.head G.head F'.head G'.head) (D.comp F.tail G.tail F'.tail G'.tail)
    (box_comp_iso D F G F' G')

/-- The cell of the comparison. -/
theorem cell_boxComp (F : Hom P P') (G : Hom Q Q') (F' : Hom P' P'') (G' : Hom Q' Q'') :
    cell (boxComp D F G F' G').hom.1 =
      cell (D.comp F.head G.head F'.head G'.head).hom * arr (tensor D P'' Q'').fn :=
  cell_plain _ _ (box_comp_iso D F G F' G')

/-- Products of composites with a 1-morphism on the left. -/
theorem cell_boxMap_whiskerLeft (F : Hom P P') (G : Hom Q Q') {F₁ F₁' : Hom P' P''}
    {G₁ G₁' : Hom Q' Q''} (α : F₁ ⟶ F₁') (β : G₁ ⟶ G₁') :
    cell (whiskerLeft (box D F G) (boxMap D α β)).1 ++ cell (boxComp D F G F₁' G₁').hom.1 =
      cell (boxComp D F G F₁ G₁).hom.1 ++
        cell (boxMap D (whiskerLeft F α) (whiskerLeft G β)).1 := by
  rw [cell_boxComp, cell_boxComp]
  exact image_whiskerLeft (D.product i j l) (pair F G) (pairMap α β)

/-- Products of composites with a 1-morphism on the right. -/
theorem cell_boxMap_whiskerRight {F F' : Hom P P'} {G G' : Hom Q Q'} (α : F ⟶ F') (β : G ⟶ G')
    (F₁ : Hom P' P'') (G₁ : Hom Q' Q'') :
    cell (whiskerRight (boxMap D α β) (box D F₁ G₁)).1 ++ cell (boxComp D F' G' F₁ G₁).hom.1 =
      cell (boxComp D F G F₁ G₁).hom.1 ++
        cell (boxMap D (whiskerRight α F₁) (whiskerRight β G₁)).1 := by
  rw [cell_boxComp, cell_boxComp]
  refine (image_whiskerRight (D.product i j l) (pairMap α β) (pair F₁ G₁)).trans
    (congrArg₂ (· ++ ·) rfl ?_)
  rw [boxMap, cell_imageMap, cell_imageMap, cell_pair_whiskerRight]
  rfl

/-- The comparison is natural. -/
theorem boxComp_natural {F₁ F₂ : Hom P P'} {G₁ G₂ : Hom Q Q'} {F₁' F₂' : Hom P' P''}
    {G₁' G₂' : Hom Q' Q''} (α : F₁ ⟶ F₂) (β : G₁ ⟶ G₂) (α' : F₁' ⟶ F₂') (β' : G₁' ⟶ G₂') :
    (whiskerRight (boxMap D α β) (box D F₁' G₁') ≫ whiskerLeft (box D F₂ G₂) (boxMap D α' β')) ≫
        (boxComp D F₂ G₂ F₂' G₂').hom =
      (boxComp D F₁ G₁ F₁' G₁').hom ≫ boxMap D (whiskerRight α F₁' ≫ whiskerLeft F₂ α')
        (whiskerRight β G₁' ≫ whiskerLeft G₂ β') := by
  refine Subtype.ext (cell_injective ?_)
  rw [boxMap_comp, comp_cell, comp_cell, comp_cell, comp_cell, vert_assoc, cell_boxMap_whiskerLeft,
    ← vert_assoc, cell_boxMap_whiskerRight, vert_assoc]

/-- The comparison is associative. -/
theorem boxComp_assoc (F : Hom P P') (G : Hom Q Q') (F' : Hom P' P'') (G' : Hom Q' Q'')
    (F'' : Hom P'' P''') (G'' : Hom Q'' Q''') :
    cell (whiskerRight (boxComp D F G F' G').hom (box D F'' G'') ≫
        (boxComp D (F.comp F') (G.comp G') F'' G'').hom).1 =
      cell (whiskerLeft (box D F G) (boxComp D F' G' F'' G'').hom ≫
        (boxComp D F G (F'.comp F'') (G'.comp G'')).hom).1 := by
  have h₁ : cell (whiskerRight (boxComp D F G F' G').hom (box D F'' G'')).1 =
      (cell (D.comp F.head G.head F'.head G'.head).hom * arr (D.box F''.head G''.head)) *
        arr (tensor D P''' Q''').fn := by
    rw [horiz_assoc, ← arr_comp]
    exact whiskerRight_cell_of (cell_boxComp D F G F' G') (box D F'' G'')
  have h₂ : cell (whiskerLeft (box D F G) (boxComp D F' G' F'' G'').hom).1 =
      (arr (D.box F.head G.head) * cell (D.comp F'.head G'.head F''.head G''.head).hom) *
        arr (tensor D P''' Q''').fn := by
    rw [horiz_assoc]
    exact (cell_whiskerLeft _ _).trans (congrArg₂ (· * ·) rfl (cell_boxComp D F' G' F'' G''))
  rw [comp_cell, comp_cell, cell_boxComp, cell_boxComp, h₁, h₂, ← cell_whiskerRight _ (D.box _ _),
    ← cell_whiskerLeft (D.box F.head G.head), ← vert_horiz_arr_of _ rfl,
    ← vert_horiz_arr_of _ rfl, cell_whiskerRight, cell_whiskerLeft]
  exact congrArg (· * _) (D.comp_assoc F.head G.head F'.head G'.head F''.head G''.head)

/-- The comparison is compatible with products of three factors. -/
theorem boxComp_tensor (F : Hom P P') (G : Hom Q Q') (H : Hom R R') (F' : Hom P' P'')
    (G' : Hom Q' Q'') (H' : Hom R' R'') :
    cell ((boxComp D (box D F G) H (box D F' G') H').hom ≫
        boxMap D (boxComp D F G F' G').hom (𝟙 (H.comp H'))).1 =
      cell ((boxComp D F (box D G H) F' (box D G' H')).hom ≫
        boxMap D (𝟙 (F.comp F')) (boxComp D G H G' H').hom).1 := by
  have h₁ : cell (boxMap D (boxComp D F G F' G').hom (𝟙 (H.comp H'))).1 =
      cell (D.map (D.comp F.head G.head F'.head G'.head).hom (𝟙 (H.head ≫ H'.head))) *
        arr (tensor D (tensor D P'' Q'') R'').fn :=
    cell_boxMap_of D (cell_boxComp D F G F' G') (id_cell _)
  have h₂ : cell (boxMap D (𝟙 (F.comp F')) (boxComp D G H G' H').hom).1 =
      cell (D.map (𝟙 (F.head ≫ F'.head)) (D.comp G.head H.head G'.head H'.head).hom) *
        arr (tensor D P'' (tensor D Q'' R'')).fn :=
    cell_boxMap_of D (id_cell _) (cell_boxComp D G H G' H')
  rw [comp_cell, comp_cell, cell_boxComp, cell_boxComp, h₁, h₂, ← vert_horiz_arr_of _ rfl,
    ← vert_horiz_arr_of _ rfl]
  exact congrArg₂ (· * ·) (D.comp_tensor F.head G.head H.head F'.head G'.head H'.head)
    (congrArg (fun X : Splitting (D.hom i m) => arr X.fn) (tensor_assoc D P'' Q'' R''))

/-- Products of 1-morphisms are associative. -/
theorem box_assoc (F : Hom P P') (G : Hom Q Q') (H : Hom R R') :
    box D (box D F G) H ≍ box D F (box D G H) :=
  heq_of_cells (tensor_assoc D P Q R) (tensor_assoc D P' Q' R')
    (D.arr_box_assoc F.head G.head H.head) (D.arr_box_assoc F.tail G.tail H.tail)
    (D.carry_assoc F.lft_eq F.car_eq F.iso.hom G.lft_eq G.car_eq G.iso.hom H.lft_eq H.car_eq
      H.iso.hom)

/-- Products of 2-morphisms are associative. -/
theorem boxMap_assoc {F F' : Hom P P'} {G G' : Hom Q Q'} {H H' : Hom R R'} (α : F ⟶ F')
    (β : G ⟶ G') (γ : H ⟶ H') :
    cell (boxMap D (boxMap D α β) γ).1 = cell (boxMap D α (boxMap D β γ)).1 :=
  D.carry_assoc F.car_eq F'.car_eq α.1 G.car_eq G'.car_eq β.1 H.car_eq H'.car_eq γ.1

/-- The unit is a left unit for products of 1-morphisms. -/
theorem unit_box {P P' : Splitting (D.hom i j)} (F : Hom P P') :
    box D (one (whole (D.unit i))) F ≍ F :=
  heq_of_cells (unit_tensor D P) (unit_tensor D P') (D.arr_unit_box F.head) (D.arr_unit_box F.tail)
    (D.unit_carry F.lft_eq F.car_eq F.iso.hom)

/-- The unit is a right unit for products of 1-morphisms. -/
theorem box_unit {P P' : Splitting (D.hom i j)} (F : Hom P P') :
    box D F (one (whole (D.unit j))) ≍ F :=
  heq_of_cells (tensor_unit D P) (tensor_unit D P') (D.arr_box_unit F.head) (D.arr_box_unit F.tail)
    (D.carry_unit F.lft_eq F.car_eq F.iso.hom)

/-- Products of identities of objects are identities. -/
theorem box_one (P : Splitting (D.hom i j)) (Q : Splitting (D.hom j l)) :
    box D (one P) (one Q) = one (tensor D P Q) :=
  ext_cell rfl rfl (by
    have h₁ := D.comp_one_left P.fn Q.fn P.one_eq Q.one
    have h₂ := cell_inv (e' := Iso.refl _) (D.comp_one_right P.one Q.one_eq P.fn Q.fn)
    have e₁ : P.one ≫ P.fn = P.fn := by rw [P.one_eq, Strict.id_comp]
    have e₂ : Q.fn ≫ Q.one = Q.fn := by rw [Q.one_eq, Strict.comp_id]
    change cell (D.carry (one P).lft_eq (one P).car_eq (𝟙 P.fn) (one Q).lft_eq (one Q).car_eq
      (𝟙 Q.fn)) = arr (D.box P.fn Q.fn)
    rw [GrayBox.carry, cell_comp_casts, h₁, h₂, D.map_id, Iso.refl_inv, e₁, e₂, vert_arr, vert_arr])

/-- Composites of products with an identity on the left. -/
theorem box_comp_box_one (F : Hom P P') (G : Hom Q Q') (G' : Hom Q' Q'') :
    (box D F G).comp (box D (one P') G') = box D F (G.comp G') := by
  have h₁ := D.comp_one_left F.head G.head P'.one_eq G'.head
  have h₂ := D.comp_one_left F.tail G.tail P'.one_eq G'.tail
  have h := box_comp_iso D F G (one P') G'
  rw [comp_one, h₁, h₂, ← arr_comp, ← arr_comp,
    vert_arr_of ((congrArg (· ≫ _) (dom_eq h₁).symm).trans (Strict.assoc _ _ _))] at h
  exact ext_cell (dom_eq h₁) (dom_eq h₂) (h.trans (arr_vert _))

/-- Composites of products with an identity on the right. -/
theorem box_one_comp_box (F : Hom P P') (F' : Hom P' P'') (G : Hom Q Q') :
    (box D F (one Q)).comp (box D F' G) = box D (F.comp F') G := by
  have h₁ := D.comp_one_right F.head Q.one_eq F'.head G.head
  have h₂ := D.comp_one_right F.tail Q.one_eq F'.tail G.tail
  have h := box_comp_iso D F (one Q) F' G
  rw [one_comp, h₁, h₂, ← arr_comp, ← arr_comp,
    vert_arr_of ((congrArg (· ≫ _) (dom_eq h₁).symm).trans (Strict.assoc _ _ _))] at h
  exact ext_cell (dom_eq h₁) (dom_eq h₂) (h.trans (arr_vert _))

/-- The comparison is trivial when the second factor on the left is an identity. -/
theorem total_boxComp_one_left (F : Hom P P') (G : Hom Q Q') (G' : Hom Q' Q'') :
    (core (D.hom i l)).total (boxComp D F G (one P') G').hom =
      (core (D.hom i l)).total (𝟙 (box D F (G.comp G'))) :=
  total_eq rfl rfl (heq_of_eq (box_comp_box_one D F G G'))
    (heq_of_eq (congrArg (box D · (G.comp G')) (comp_one F))) (by
      rw [cell_boxComp, id_cell, D.comp_one_left _ _ P'.one_eq])

/-- The comparison is trivial when the first factor on the right is an identity. -/
theorem total_boxComp_one_right (F : Hom P P') (F' : Hom P' P'') (G : Hom Q Q') :
    (core (D.hom i l)).total (boxComp D F (one Q) F' G).hom =
      (core (D.hom i l)).total (𝟙 (box D (F.comp F') G)) :=
  total_eq rfl rfl (heq_of_eq (box_one_comp_box D F F' G))
    (heq_of_eq (congrArg (box D (F.comp F')) (one_comp G))) (by
      rw [cell_boxComp, id_cell, D.comp_one_right _ Q.one_eq])

/-- Products of 2-morphisms are additive on the left. -/
theorem boxMap_add_left {F F' : Hom P P'} {G G' : Hom Q Q'} (α α' : F ⟶ F') (β : G ⟶ G') :
    boxMap D (α + α') β = boxMap D α β + boxMap D α' β :=
  Subtype.ext (by
    change D.carry F.car_eq F'.car_eq (α.1 + α'.1) G.car_eq G'.car_eq β.1 =
      D.carry F.car_eq F'.car_eq α.1 G.car_eq G'.car_eq β.1 +
        D.carry F.car_eq F'.car_eq α'.1 G.car_eq G'.car_eq β.1
    simp only [GrayBox.carry, D.map_add_left, Preadditive.add_comp, Preadditive.comp_add])

/-- Products of 2-morphisms are additive on the right. -/
theorem boxMap_add_right {F F' : Hom P P'} {G G' : Hom Q Q'} (α : F ⟶ F') (β β' : G ⟶ G') :
    boxMap D α (β + β') = boxMap D α β + boxMap D α β' :=
  Subtype.ext (by
    change D.carry F.car_eq F'.car_eq α.1 G.car_eq G'.car_eq (β.1 + β'.1) =
      D.carry F.car_eq F'.car_eq α.1 G.car_eq G'.car_eq β.1 +
        D.carry F.car_eq F'.car_eq α.1 G.car_eq G'.car_eq β'.1
    simp only [GrayBox.carry, D.map_add_right, Preadditive.add_comp, Preadditive.comp_add])

/-- Products of 2-morphisms are homogeneous on the left. -/
theorem boxMap_smul_left {F F' : Hom P P'} {G G' : Hom Q Q'} (c : k) (α : F ⟶ F') (β : G ⟶ G') :
    boxMap D (c • α) β = c • boxMap D α β :=
  Subtype.ext (by
    change D.carry F.car_eq F'.car_eq (c • α.1) G.car_eq G'.car_eq β.1 =
      c • D.carry F.car_eq F'.car_eq α.1 G.car_eq G'.car_eq β.1
    simp only [GrayBox.carry, D.map_smul_left, Linear.smul_comp, Linear.comp_smul])

/-- Products of 2-morphisms are homogeneous on the right. -/
theorem boxMap_smul_right {F F' : Hom P P'} {G G' : Hom Q Q'} (c : k) (α : F ⟶ F') (β : G ⟶ G') :
    boxMap D α (c • β) = c • boxMap D α β :=
  Subtype.ext (by
    change D.carry F.car_eq F'.car_eq α.1 G.car_eq G'.car_eq (c • β.1) =
      c • D.carry F.car_eq F'.car_eq α.1 G.car_eq G'.car_eq β.1
    simp only [GrayBox.carry, D.map_smul_right, Linear.smul_comp, Linear.comp_smul])

end Hom

/-- The linear Gray category of splittings. -/
def grayCore : GrayCore.{w, u} k ι where
  hom i j := core (D.hom i j)
  unit i := whole (D.unit i)
  tensor := tensor D
  box := Hom.box D
  map := Hom.boxMap D
  map_id F G := Hom.imageMap_id (D.product _ _ _) (Hom.pair F G)
  map_comp := Hom.boxMap_comp D
  map_add_left := Hom.boxMap_add_left D
  map_add_right := Hom.boxMap_add_right D
  map_smul_left := Hom.boxMap_smul_left D
  map_smul_right := Hom.boxMap_smul_right D
  box_one := Hom.box_one D
  comp := Hom.boxComp D
  comp_natural := Hom.boxComp_natural D
  comp_assoc F G F' G' F'' G'' := total_eq rfl rfl (heq_of_eq (Hom.comp_assoc _ _ _))
    (heq_of_eq (congrArg₂ (Hom.box D) (Hom.comp_assoc F F' F'') (Hom.comp_assoc G G' G'')))
    (Hom.boxComp_assoc D F G F' G' F'' G'')
  comp_one_left := Hom.total_boxComp_one_left D
  comp_one_right := Hom.total_boxComp_one_right D
  unit_map {_ _ P P' F F'} α := total_eq (unit_tensor D P) (unit_tensor D P') (Hom.unit_box D F)
    (Hom.unit_box D F') (D.unit_carry F.car_eq F'.car_eq α.1)
  map_unit {_ _ P P' F F'} α := total_eq (tensor_unit D P) (tensor_unit D P') (Hom.box_unit D F)
    (Hom.box_unit D F') (D.carry_unit F.car_eq F'.car_eq α.1)
  map_assoc α β γ := total_eq (tensor_assoc D _ _ _) (tensor_assoc D _ _ _) (Hom.box_assoc D _ _ _)
    (Hom.box_assoc D _ _ _) (Hom.boxMap_assoc D α β γ)
  comp_tensor F G H F' G' H' := total_eq (tensor_assoc D _ _ _) (tensor_assoc D _ _ _)
    (Hom.comp_heq (tensor_assoc D _ _ _) (tensor_assoc D _ _ _) (tensor_assoc D _ _ _)
      (Hom.box_assoc D F G H) (Hom.box_assoc D F' G' H')) (Hom.box_assoc D _ _ _)
    (Hom.boxComp_tensor D F G H F' G' H')

end FurtherProofs.GrayCategories.Splitting
