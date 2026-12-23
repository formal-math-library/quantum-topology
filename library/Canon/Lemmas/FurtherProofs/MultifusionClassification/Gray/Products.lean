/-
The product of 1- and 2-morphisms in a linear Gray category.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Box
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Interchange

/-!
# The products of a linear Gray category

The product of two 1-morphisms `f : x ⟶ x'` and `g : y ⟶ y'` of a linear Gray category is
`f ⊠ g = (f ⊗ y) ≫ (x' ⊗ g)`.  It is strictly associative and unital, also on 2-morphisms, and the
interchange compares `(f ⊠ g) ≫ (f' ⊠ g')` with `(f ≫ f') ⊠ (g ≫ g')`.

* `FurtherProofs.GrayCategories.box`, `FurtherProofs.GrayCategories.boxMap`: the products.
* `FurtherProofs.GrayCategories.boxComp`: the comparison.
* `FurtherProofs.GrayCategories.toBox`: all their laws.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

/-- The product of two 1-morphisms. -/
def box {x x' : D.hom i j} {y y' : D.hom j l} (f : x ⟶ x') (g : y ⟶ y') :
    D.tensor x y ⟶ D.tensor x' y' :=
  ((D.right y).map x x').obj f ≫ ((D.left x').map y y').obj g

/-- The product of two 2-morphisms. -/
def boxMap {x x' : D.hom i j} {y y' : D.hom j l} {f f' : x ⟶ x'} {g g' : y ⟶ y'} (α : f ⟶ f')
    (β : g ⟶ g') : box D f g ⟶ box D f' g' :=
  ((D.right y).map x x').map α ▷ ((D.left x').map y y').obj g ≫
    ((D.right y).map x x').obj f' ◁ ((D.left x').map y y').map β

/-- The cell of a product of 2-morphisms. -/
theorem cell_boxMap {x x' : D.hom i j} {y y' : D.hom j l} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (α : f ⟶ f') (β : g ⟶ g') : cell (boxMap D α β) =
      cell (((D.right y).map x x').map α) * cell (((D.left x').map y y').map β) := by
  rw [cell_horiz]
  rfl

/-- The comparison of a composite of products with the product of composites. -/
def boxComp {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} (f : x ⟶ x') (g : y ⟶ y')
    (f' : x' ⟶ x'') (g' : y' ⟶ y'') :
    box D f g ≫ box D f' g' ≅ box D (f ≫ f') (g ≫ g') :=
  eqToIso (by simp only [box, Strict.assoc]) ≪≫
    whiskerLeftIso (((D.right y).map x x').obj f)
      (whiskerRightIso (D.interchange f' g).symm (((D.left x'').map y' y'').obj g')) ≪≫
    eqToIso (by simp only [box, Strict.assoc, (D.right _).map_comp, (D.left _).map_comp])

/-- The cell of the comparison. -/
theorem cell_boxComp {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} (f : x ⟶ x') (g : y ⟶ y')
    (f' : x' ⟶ x'') (g' : y' ⟶ y'') : cell (boxComp D f g f' g').hom =
      arr (((D.right y).map x x').obj f) * (cell (D.interchange f' g).inv *
        arr (((D.left x'').map y' y'').obj g')) := by
  simp only [boxComp, Iso.trans_hom, eqToIso.hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.symm_hom, ↓cell_eqToHom_comp, ↓cell_comp_eqToHom, cell_whiskerLeft, cell_whiskerRight]

/-- Products of 2-morphisms are additive on the left. -/
theorem boxMap_add_left {x x' : D.hom i j} {y y' : D.hom j l} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (α α' : f ⟶ f') (β : g ⟶ g') : boxMap D (α + α') β = boxMap D α β + boxMap D α' β := by
  have := ((D.right y).linear x x').1
  simp only [boxMap, Functor.map_add, LocallyLinear.add_whiskerRight (k := k)]
  exact Preadditive.add_comp _ _ _ _ _ _

/-- Products of 2-morphisms are additive on the right. -/
theorem boxMap_add_right {x x' : D.hom i j} {y y' : D.hom j l} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (α : f ⟶ f') (β β' : g ⟶ g') : boxMap D α (β + β') = boxMap D α β + boxMap D α β' := by
  have := ((D.left x').linear y y').1
  simp only [boxMap, Functor.map_add, LocallyLinear.whiskerLeft_add (k := k)]
  exact Preadditive.comp_add _ _ _ _ _ _

/-- Products of 2-morphisms are homogeneous on the left. -/
theorem boxMap_smul_left {x x' : D.hom i j} {y y' : D.hom j l} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (c : k) (α : f ⟶ f') (β : g ⟶ g') : boxMap D (c • α) β = c • boxMap D α β := by
  have := ((D.right y).linear x x').1
  have := ((D.right y).linear x x').2
  simp only [boxMap, Functor.map_smul, LocallyLinear.smul_whiskerRight]
  exact Linear.smul_comp _ _ _ _ _ _

/-- Products of 2-morphisms are homogeneous on the right. -/
theorem boxMap_smul_right {x x' : D.hom i j} {y y' : D.hom j l} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (c : k) (α : f ⟶ f') (β : g ⟶ g') : boxMap D α (c • β) = c • boxMap D α β := by
  have := ((D.left x').linear y y').1
  have := ((D.left x').linear y y').2
  simp only [boxMap, Functor.map_smul, LocallyLinear.whiskerLeft_smul]
  exact Linear.comp_smul _ _ _ _ _ _

/-- The comparison is natural. -/
theorem boxComp_natural {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} {f₁ f₂ : x ⟶ x'}
    {g₁ g₂ : y ⟶ y'} {f₁' f₂' : x' ⟶ x''} {g₁' g₂' : y' ⟶ y''} (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂)
    (α' : f₁' ⟶ f₂') (β' : g₁' ⟶ g₂') :
    (boxMap D α β ▷ box D f₁' g₁' ≫ box D f₂ g₂ ◁ boxMap D α' β') ≫
        (boxComp D f₂ g₂ f₂' g₂').hom =
      (boxComp D f₁ g₁ f₁' g₁').hom ≫
        boxMap D (α ▷ f₁' ≫ f₂ ◁ α') (β ▷ g₁' ≫ g₂ ◁ β') := by
  refine cell_injective ?_
  rw [cell_comp, ← cell_horiz, cell_comp, cell_boxMap, cell_boxMap, cell_boxMap, cell_boxComp,
    cell_boxComp, horiz_assoc, ← horiz_assoc (cell _) (cell _) (cell _)]
  rw [cell_horiz (((D.left x').map y y').map β) (((D.right y').map x' x'').map α'),
    horiz_vert_triple,
    ← cell_horiz (((D.left x').map y y').map β) (((D.right y').map x' x'').map α'),
    cell_inv_natural]
  rw [cell_map_horiz, cell_map_horiz, vert_arr, vert_arr, horiz_assoc (cell _) (cell _),
    ← horiz_assoc (cell (((D.right y).map x' x'').map α')),
    cell_horiz (((D.right y).map x' x'').map α') (((D.left x'').map y y').map β),
    horiz_vert_triple, arr_vert, arr_vert]

/-- The cell of a product of 1-morphisms. -/
theorem arr_box {x x' : D.hom i j} {y y' : D.hom j l} (f : x ⟶ x') (g : y ⟶ y') :
    arr (box D f g) =
      arr (((D.right y).map x x').obj f) * arr (((D.left x').map y y').obj g) :=
  arr_comp _ _

/-- The comparison is associative. -/
theorem boxComp_assoc {x x' x'' x''' : D.hom i j} {y y' y'' y''' : D.hom j l} (f : x ⟶ x')
    (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') (f'' : x'' ⟶ x''') (g'' : y'' ⟶ y''') :
    (cell (boxComp D f g f' g').hom * arr (box D f'' g'')) ++
        cell (boxComp D (f ≫ f') (g ≫ g') f'' g'').hom =
      (arr (box D f g) * cell (boxComp D f' g' f'' g'').hom) ++
        cell (boxComp D f g (f' ≫ f'') (g' ≫ g'')).hom := by
  have h₁ := cell_inv_comp_right D f'' g g'
  have h₂ := cell_inv_comp_left D f' f'' g
  rw [← cell_whiskerLeft, ← cell_whiskerRight] at h₁ h₂
  simp only [cell_boxComp, arr_box, whisker_of_eq h₁, whisker_of_eq h₂]
  have h₃ := exchange_whisker rfl rfl rfl (((D.right y).map x x').obj f) (D.interchange f' g).inv
    (D.interchange f'' g').inv (((D.left x''').map y'' y''').obj g'')
  simp only [arr_comp, arr_right_comp, arr_left_comp, cell_whiskerLeft, cell_whiskerRight,
    horiz_assoc] at h₃ ⊢
  rw [← vert_assoc, h₃, vert_assoc]

/-- Products with an object on the right preserve products of 2-morphisms. -/
theorem cell_right_boxMap (c : D.hom l m) {x x' : D.hom i j} {y y' : D.hom j l} {f f' : x ⟶ x'}
    {g g' : y ⟶ y'} (α : f ⟶ f') (β : g ⟶ g') :
    cell (((D.right c).map _ _).map (boxMap D α β)) =
      cell (((D.right c).map _ _).map (((D.right y).map x x').map α)) *
        cell (((D.right c).map _ _).map (((D.left x').map y y').map β)) :=
  cell_map_horiz (D.right c) _ _

/-- Products with an object on the left preserve products of 2-morphisms. -/
theorem cell_left_boxMap (c : D.hom m i) {x x' : D.hom i j} {y y' : D.hom j l} {f f' : x ⟶ x'}
    {g g' : y ⟶ y'} (α : f ⟶ f') (β : g ⟶ g') :
    cell (((D.left c).map _ _).map (boxMap D α β)) =
      cell (((D.left c).map _ _).map (((D.right y).map x x').map α)) *
        cell (((D.left c).map _ _).map (((D.left x').map y y').map β)) :=
  cell_map_horiz (D.left c) _ _

/-- The comparison is trivial when the second factor on the left is an identity. -/
theorem boxComp_id_left {x x' : D.hom i j} {y y' y'' : D.hom j l} (f : x ⟶ x') (g : y ⟶ y')
    (g' : y' ⟶ y'') :
    cell (boxComp D f g (𝟙 x') g').hom = arr (box D f (g ≫ g')) := by
  rw [cell_boxComp, cell_inv_id_left, arr_box, arr_left_comp]

/-- The comparison is trivial when the first factor on the right is an identity. -/
theorem boxComp_id_right {x x' x'' : D.hom i j} {y y' : D.hom j l} (f : x ⟶ x') (f' : x' ⟶ x'')
    (g' : y ⟶ y') : cell (boxComp D f (𝟙 y) f' g').hom = arr (box D (f ≫ f') g') := by
  rw [cell_boxComp, cell_inv_id_right, arr_box, arr_right_comp, horiz_assoc]

/-- The unit is a left unit for products. -/
theorem unit_boxMap {x x' : D.hom i j} {f f' : x ⟶ x'} (α : f ⟶ f') :
    cell (boxMap D (𝟙 (𝟙 (D.unit i))) α) = cell α := by
  have h : cell (((D.left (D.unit i)).map x x').map α) = cell α :=
    cell_functor (D.unit_tensor x) (D.unit_tensor x') (D.left_unit x x') α
  rw [cell_boxMap, CategoryTheory.Functor.map_id, cell_id, arr_right_id, arr_id_horiz, h]

/-- The unit is a right unit for products. -/
theorem boxMap_unit {x x' : D.hom i j} {f f' : x ⟶ x'} (α : f ⟶ f') :
    cell (boxMap D α (𝟙 (𝟙 (D.unit j)))) = cell α := by
  have h : cell (((D.right (D.unit j)).map x x').map α) = cell α :=
    cell_functor (D.tensor_unit x) (D.tensor_unit x') (D.right_unit x x') α
  rw [cell_boxMap, CategoryTheory.Functor.map_id, cell_id, arr_left_id, horiz_arr_id, h]

/-- Products are associative. -/
theorem boxMap_assoc {x x' : D.hom i j} {y y' : D.hom j l} {z z' : D.hom l m} {f f' : x ⟶ x'}
    {g g' : y ⟶ y'} {h h' : z ⟶ z'} (α : f ⟶ f') (β : g ⟶ g') (γ : h ⟶ h') :
    cell (boxMap D (boxMap D α β) γ) = cell (boxMap D α (boxMap D β γ)) := by
  rw [cell_boxMap, cell_boxMap, cell_right_boxMap, cell_left_boxMap, cell_right_tensor,
    cell_left_tensor, cell_left_right, horiz_assoc]

/-- Products with an object on the right preserve products of 1-morphisms. -/
theorem arr_right_box (c : D.hom l m) {x x' : D.hom i j} {y y' : D.hom j l} (f : x ⟶ x')
    (g : y ⟶ y') : arr (((D.right c).map _ _).obj (box D f g)) =
      arr (((D.right (D.tensor y c)).map x x').obj f) *
        arr (((D.right c).map _ _).obj (((D.left x').map y y').obj g)) :=
  (arr_right_comp D _ _ c).trans (by rw [arr_right_tensor])

/-- Products with an object on the left preserve products of 1-morphisms. -/
theorem arr_left_box (c : D.hom m i) {x x' : D.hom i j} {y y' : D.hom j l} (f : x ⟶ x')
    (g : y ⟶ y') : arr (((D.left c).map _ _).obj (box D f g)) =
      arr (((D.right y).map _ _).obj (((D.left c).map x x').obj f)) *
        arr (((D.left (D.tensor c x')).map y y').obj g) :=
  (arr_left_comp D c _ _).trans (by rw [arr_left_tensor, arr_left_right])

/-- The comparison is compatible with products of three factors. -/
theorem boxComp_tensor {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} {z z' z'' : D.hom l m}
    (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') (f' : x' ⟶ x'') (g' : y' ⟶ y'') (h' : z' ⟶ z'') :
    cell (boxComp D (box D f g) h (box D f' g') h').hom ++
        cell (boxMap D (boxComp D f g f' g').hom (𝟙 (h ≫ h'))) =
      cell (boxComp D f (box D g h) f' (box D g' h')).hom ++
        cell (boxMap D (𝟙 (f ≫ f')) (boxComp D g h g' h').hom) := by
  have h₁ : cell (D.interchange (box D f' g') h).inv = _ := cell_inv_comp_left D
    (((D.right y').map x' x'').obj f') (((D.left x'').map y' y'').obj g') h
  have h₂ : cell (D.interchange f' (box D g h)).inv = _ := cell_inv_comp_right D f'
    (((D.right z).map y y').obj g) (((D.left y').map z z').obj h)
  have h₃ := cell_map_triple (D.right z) (cell_boxComp D f g f' g')
  have h₄ := cell_map_triple (D.left x'') (cell_boxComp D g h g' h')
  have m₁ := cell_inv (cell_middle_interchange D y' f' h)
  have m₂ := cell_inv (e := ((D.left x'').map _ _).mapIso (D.interchange g' h))
    (cell_left_interchange D x'' g' h)
  have m₃ := cell_inv (e := ((D.right z).map _ _).mapIso (D.interchange f' g))
    (cell_right_interchange D z f' g)
  rw [← cell_whiskerLeft, ← cell_whiskerRight] at h₁ h₂
  rw [cell_boxComp, cell_boxComp, whisker_of_eq h₁, whisker_of_eq h₂, cell_boxMap, cell_boxMap, h₃,
    h₄]
  rw [CategoryTheory.Functor.mapIso_inv] at m₂ m₃
  have e := exchange_whisker rfl (D.tensor_assoc x'' y' z).symm rfl
    (((D.right (D.tensor y z)).map x x').obj f)
    (D.interchange f' (((D.right z).map y y').obj g)).inv
    (D.interchange (((D.left x'').map y' y'').obj g') h).inv
    (((D.left (D.tensor x'' y'')).map z' z'').obj h')
  simp only [CategoryTheory.Functor.map_id, cell_id, arr_comp, arr_right_comp, arr_left_comp,
    arr_right_box, arr_left_box, cell_whiskerLeft, cell_whiskerRight, horiz_assoc, vert_assoc,
    m₁, m₂, m₃, arr_right_tensor, arr_left_tensor, arr_left_right] at e ⊢
  rw [e]

/-- A linear Gray category with its products of 1- and 2-morphisms. -/
def toBox : GrayBox.{w, u} k ι where
  hom := D.hom
  unit := D.unit
  tensor := D.tensor
  box := box D
  map := boxMap D
  map_id f g := by simp [boxMap, box]
  map_comp α α' β β' := by
    refine cell_injective ?_
    rw [cell_comp, cell_boxMap, cell_boxMap, cell_boxMap, horiz_vert, Functor.map_comp,
      Functor.map_comp, cell_comp, cell_comp]
  map_add_left := boxMap_add_left D
  map_add_right := boxMap_add_right D
  map_smul_left := boxMap_smul_left D
  map_smul_right := boxMap_smul_right D
  box_id x y := by
    simp only [box, (D.right _).map_id, (D.left _).map_id]
    exact Strict.id_comp _
  comp := boxComp D
  comp_natural := boxComp_natural D
  comp_assoc := boxComp_assoc D
  comp_id_left := boxComp_id_left D
  comp_id_right := boxComp_id_right D
  unit_map := unit_boxMap D
  map_unit := boxMap_unit D
  map_assoc := boxMap_assoc D
  comp_tensor := boxComp_tensor D

end FurtherProofs.GrayCategories
