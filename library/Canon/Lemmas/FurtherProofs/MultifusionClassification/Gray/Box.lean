/-
Linear Gray categories from one product of 1- and 2-morphisms.
-/
import Canon.HigherFusion.FusionTwo.Classification.GrayCat
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Cells

/-!
# Linear Gray categories from products of 1- and 2-morphisms

A linear Gray category has a product `f ⊠ g` of 1-morphisms `f : x ⟶ x'` and `g : y ⟶ y'`, and of
2-morphisms.  It is strictly associative and unital, and it respects composition up to a
comparison `(f ⊠ g) ≫ (f' ⊠ g') ≅ (f ≫ f') ⊠ (g ≫ g')`.  Here a linear Gray category is built from
such a product and its comparison.

* `FurtherProofs.GrayCategories.GrayBox k ι`: products with their comparison.
* `FurtherProofs.GrayCategories.GrayBox.toGrayCat`: the linear Gray category.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.GrayCategories

/-- A linear Gray category given by the products `f ⊠ g` of 1-morphisms and of 2-morphisms, and
their comparison with composition. -/
structure GrayBox (k : Type w) [Field k] (ι : Type) where
  /-- The 2-category of morphisms from `i` to `j`. -/
  hom (i j : ι) : LinearTwoCat.{w, u} k
  /-- The unit of an object. -/
  unit (i : ι) : hom i i
  /-- The product of objects. -/
  tensor {i j l : ι} : hom i j → hom j l → hom i l
  /-- The product of 1-morphisms. -/
  box {i j l : ι} {x x' : hom i j} {y y' : hom j l} (f : x ⟶ x') (g : y ⟶ y') :
    tensor x y ⟶ tensor x' y'
  /-- The product of 2-morphisms. -/
  map {i j l : ι} {x x' : hom i j} {y y' : hom j l} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (α : f ⟶ f') (β : g ⟶ g') : box f g ⟶ box f' g'
  /-- Products of identities are identities. -/
  map_id {i j l : ι} {x x' : hom i j} {y y' : hom j l} (f : x ⟶ x') (g : y ⟶ y') :
    map (𝟙 f) (𝟙 g) = 𝟙 (box f g)
  /-- Products respect composition of 2-morphisms. -/
  map_comp {i j l : ι} {x x' : hom i j} {y y' : hom j l} {f f' f'' : x ⟶ x'} {g g' g'' : y ⟶ y'}
    (α : f ⟶ f') (α' : f' ⟶ f'') (β : g ⟶ g') (β' : g' ⟶ g'') :
    map (α ≫ α') (β ≫ β') = map α β ≫ map α' β'
  /-- Products are additive on the left. -/
  map_add_left {i j l : ι} {x x' : hom i j} {y y' : hom j l} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (α α' : f ⟶ f') (β : g ⟶ g') : map (α + α') β = map α β + map α' β
  /-- Products are additive on the right. -/
  map_add_right {i j l : ι} {x x' : hom i j} {y y' : hom j l} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (α : f ⟶ f') (β β' : g ⟶ g') : map α (β + β') = map α β + map α β'
  /-- Products are homogeneous on the left. -/
  map_smul_left {i j l : ι} {x x' : hom i j} {y y' : hom j l} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (c : k) (α : f ⟶ f') (β : g ⟶ g') : map (c • α) β = c • map α β
  /-- Products are homogeneous on the right. -/
  map_smul_right {i j l : ι} {x x' : hom i j} {y y' : hom j l} {f f' : x ⟶ x'} {g g' : y ⟶ y'}
    (c : k) (α : f ⟶ f') (β : g ⟶ g') : map α (c • β) = c • map α β
  /-- Products of identities of objects are identities. -/
  box_id {i j l : ι} (x : hom i j) (y : hom j l) : box (𝟙 x) (𝟙 y) = 𝟙 (tensor x y)
  /-- The comparison of a composite of products with the product of composites. -/
  comp {i j l : ι} {x x' x'' : hom i j} {y y' y'' : hom j l} (f : x ⟶ x') (g : y ⟶ y')
    (f' : x' ⟶ x'') (g' : y' ⟶ y'') : box f g ≫ box f' g' ≅ box (f ≫ f') (g ≫ g')
  /-- The comparison is natural. -/
  comp_natural {i j l : ι} {x x' x'' : hom i j} {y y' y'' : hom j l} {f₁ f₂ : x ⟶ x'}
    {g₁ g₂ : y ⟶ y'} {f₁' f₂' : x' ⟶ x''} {g₁' g₂' : y' ⟶ y''} (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂)
    (α' : f₁' ⟶ f₂') (β' : g₁' ⟶ g₂') :
    (map α β ▷ box f₁' g₁' ≫ box f₂ g₂ ◁ map α' β') ≫ (comp f₂ g₂ f₂' g₂').hom =
      (comp f₁ g₁ f₁' g₁').hom ≫ map (α ▷ f₁' ≫ f₂ ◁ α') (β ▷ g₁' ≫ g₂ ◁ β')
  /-- The comparison is associative. -/
  comp_assoc {i j l : ι} {x x' x'' x''' : hom i j} {y y' y'' y''' : hom j l} (f : x ⟶ x')
    (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') (f'' : x'' ⟶ x''') (g'' : y'' ⟶ y''') :
    (cell (comp f g f' g').hom * arr (box f'' g'')) ++ cell (comp (f ≫ f') (g ≫ g') f'' g'').hom =
      (arr (box f g) * cell (comp f' g' f'' g'').hom) ++
        cell (comp f g (f' ≫ f'') (g' ≫ g'')).hom
  /-- The comparison is trivial when the second factor on the left is an identity. -/
  comp_id_left {i j l : ι} {x x' : hom i j} {y y' y'' : hom j l} (f : x ⟶ x') (g : y ⟶ y')
    (g' : y' ⟶ y'') : cell (comp f g (𝟙 x') g').hom = arr (box f (g ≫ g'))
  /-- The comparison is trivial when the first factor on the right is an identity. -/
  comp_id_right {i j l : ι} {x x' x'' : hom i j} {y y' : hom j l} (f : x ⟶ x') (f' : x' ⟶ x'')
    (g' : y ⟶ y') : cell (comp f (𝟙 y) f' g').hom = arr (box (f ≫ f') g')
  /-- The unit is a left unit for products. -/
  unit_map {i j : ι} {x x' : hom i j} {f f' : x ⟶ x'} (α : f ⟶ f') :
    cell (map (𝟙 (𝟙 (unit i))) α) = cell α
  /-- The unit is a right unit for products. -/
  map_unit {i j : ι} {x x' : hom i j} {f f' : x ⟶ x'} (α : f ⟶ f') :
    cell (map α (𝟙 (𝟙 (unit j)))) = cell α
  /-- Products are associative. -/
  map_assoc {i j l m : ι} {x x' : hom i j} {y y' : hom j l} {z z' : hom l m} {f f' : x ⟶ x'}
    {g g' : y ⟶ y'} {h h' : z ⟶ z'} (α : f ⟶ f') (β : g ⟶ g') (γ : h ⟶ h') :
    cell (map (map α β) γ) = cell (map α (map β γ))
  /-- The comparison is compatible with products of three factors. -/
  comp_tensor {i j l m : ι} {x x' x'' : hom i j} {y y' y'' : hom j l} {z z' z'' : hom l m}
    (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') (f' : x' ⟶ x'') (g' : y' ⟶ y'') (h' : z' ⟶ z'') :
    cell (comp (box f g) h (box f' g') h').hom ++ cell (map (comp f g f' g').hom (𝟙 (h ≫ h'))) =
      cell (comp f (box g h) f' (box g' h')).hom ++ cell (map (𝟙 (f ≫ f')) (comp g h g' h').hom)

namespace GrayBox

variable {k : Type w} [Field k] {ι : Type} (D : GrayBox.{w, u} k ι) {i j l m : ι}

/-- The cell of a product depends on the cells of the factors. -/
theorem map_congr {x x' x₁ x₁' : D.hom i j} {y y' y₁ y₁' : D.hom j l} {f f' : x ⟶ x'}
    {g g' : y ⟶ y'} {α : f ⟶ f'} {β : g ⟶ g'} {f₁ f₁' : x₁ ⟶ x₁'}
    {g₁ g₁' : y₁ ⟶ y₁'} {α₁ : f₁ ⟶ f₁'} {β₁ : g₁ ⟶ g₁'} (hα : cell α = cell α₁)
    (hβ : cell β = cell β₁) : cell (D.map α β) = cell (D.map α₁ β₁) := by
  obtain ⟨rfl, rfl, h₁, h₂, h₃⟩ := cell_eq_iff.1 hα
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  obtain ⟨rfl, rfl, h₁, h₂, h₃⟩ := cell_eq_iff.1 hβ
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  obtain rfl := eq_of_heq h₃
  rfl

/-- Products respect horizontal composition up to the comparison. -/
theorem map_horiz {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} {f₁ f₂ : x ⟶ x'}
    {g₁ g₂ : y ⟶ y'} {f₁' f₂' : x' ⟶ x''} {g₁' g₂' : y' ⟶ y''} (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂)
    (α' : f₁' ⟶ f₂') (β' : g₁' ⟶ g₂') :
    (cell (D.map α β) * cell (D.map α' β')) ++ cell (D.comp f₂ g₂ f₂' g₂').hom =
      cell (D.comp f₁ g₁ f₁' g₁').hom ++
        cell (D.map (α ▷ f₁' ≫ f₂ ◁ α') (β ▷ g₁' ≫ g₂ ◁ β')) := by
  rw [cell_horiz, ← cell_comp, D.comp_natural, cell_comp]

/-- Products respect horizontal composition when one factor on the left is an identity. -/
theorem map_horiz_left {x x' : D.hom i j} {y y' y'' : D.hom j l} {f₁ f₂ : x ⟶ x'}
    {g₁ g₂ : y ⟶ y'} {g₁' g₂' : y' ⟶ y''} (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) (β' : g₁' ⟶ g₂') :
    cell (D.map α β) * cell (D.map (𝟙 (𝟙 x')) β') =
      cell (D.map α (β ▷ g₁' ≫ g₂ ◁ β')) := by
  have h := D.map_horiz α β (𝟙 (𝟙 x')) β'
  have e := D.map_congr (α := α ▷ 𝟙 x' ≫ f₂ ◁ 𝟙 (𝟙 x')) (α₁ := α)
    (β := β ▷ g₁' ≫ g₂ ◁ β') (β₁ := β ▷ g₁' ≫ g₂ ◁ β')
    (by rw [← cell_horiz, horiz_arr_id]) rfl
  rw [D.comp_id_left, D.comp_id_left, e, arr_vert] at h
  rw [← h, cell_horiz, ← dom_eq (D.comp_id_left f₂ g₂ g₂'), vert_arr]

/-- Products respect horizontal composition when one factor on the right is an identity. -/
theorem map_horiz_right {x x' x'' : D.hom i j} {y y' : D.hom j l} {f₁ f₂ : x ⟶ x'}
    {f₁' f₂' : x' ⟶ x''} {g₁' g₂' : y ⟶ y'} (α : f₁ ⟶ f₂) (α' : f₁' ⟶ f₂') (β' : g₁' ⟶ g₂') :
    cell (D.map α (𝟙 (𝟙 y))) * cell (D.map α' β') =
      cell (D.map (α ▷ f₁' ≫ f₂ ◁ α') β') := by
  have h := D.map_horiz α (𝟙 (𝟙 y)) α' β'
  have e := D.map_congr (α := α ▷ f₁' ≫ f₂ ◁ α') (α₁ := α ▷ f₁' ≫ f₂ ◁ α')
    (β := 𝟙 (𝟙 y) ▷ g₁' ≫ 𝟙 y ◁ β') (β₁ := β') rfl (by rw [← cell_horiz, arr_id_horiz])
  rw [D.comp_id_right, D.comp_id_right, e, arr_vert] at h
  rw [← h, cell_horiz, ← dom_eq (D.comp_id_right f₂ f₂' g₂'), vert_arr]

/-- The cell of a product of 1-morphisms. -/
theorem arr_box {x x' : D.hom i j} {y y' : D.hom j l} (f : x ⟶ x') (g : y ⟶ y') :
    arr (D.box f g) = cell (D.map (𝟙 f) (𝟙 g)) := by
  rw [D.map_id]

/-- Products with the identity of an object on the left. -/
def left (a : D.hom i j) : LinearTwoFun (D.hom j l) (D.hom i l) (D.tensor a) where
  map y y' :=
    { obj := fun g => D.box (𝟙 a) g
      map := fun β => D.map (𝟙 (𝟙 a)) β
      map_id := fun g => D.map_id _ _
      map_comp := fun β β' => by rw [← D.map_comp, Category.comp_id] }
  linear y y' := ⟨⟨D.map_add_right _ _ _⟩, ⟨fun _ _ => D.map_smul_right _ _ _⟩⟩
  map_id y := D.box_id a y
  map_comp p q := (dom_eq (D.comp_id_left (𝟙 a) p q)).symm
  map_whiskerLeft p q q' θ := by
    refine cell_injective ?_
    rw [cell_eqToHom_comp, cell_comp_eqToHom, cell_whiskerLeft]
    change cell (D.map _ _) = arr (D.box (𝟙 a) p) * cell (D.map _ θ)
    rw [arr_box, D.map_horiz_left]
    exact D.map_congr rfl (by rw [← cell_horiz, cell_whiskerLeft])
  map_whiskerRight η q := by
    refine cell_injective ?_
    rw [cell_eqToHom_comp, cell_comp_eqToHom, cell_whiskerRight]
    change cell (D.map _ _) = cell (D.map _ η) * arr (D.box (𝟙 a) q)
    rw [arr_box, D.map_horiz_left]
    exact D.map_congr rfl (by rw [← cell_horiz, cell_whiskerRight])

/-- Products with the identity of an object on the right. -/
def right (b : D.hom j l) : LinearTwoFun (D.hom i j) (D.hom i l) (fun a => D.tensor a b) where
  map x x' :=
    { obj := fun f => D.box f (𝟙 b)
      map := fun α => D.map α (𝟙 (𝟙 b))
      map_id := fun f => D.map_id _ _
      map_comp := fun α α' => by rw [← D.map_comp, Category.comp_id] }
  linear x x' := ⟨⟨D.map_add_left _ _ _⟩, ⟨fun _ _ => D.map_smul_left _ _ _⟩⟩
  map_id x := D.box_id x b
  map_comp p q := (dom_eq (D.comp_id_right p q (𝟙 b))).symm
  map_whiskerLeft p q q' θ := by
    refine cell_injective ?_
    rw [cell_eqToHom_comp, cell_comp_eqToHom, cell_whiskerLeft]
    change cell (D.map _ _) = arr (D.box p (𝟙 b)) * cell (D.map θ _)
    rw [arr_box, D.map_horiz_right]
    exact D.map_congr (by rw [← cell_horiz, cell_whiskerLeft]) rfl
  map_whiskerRight η q := by
    refine cell_injective ?_
    rw [cell_eqToHom_comp, cell_comp_eqToHom, cell_whiskerRight]
    change cell (D.map _ _) = cell (D.map η _) * arr (D.box q (𝟙 b))
    rw [arr_box, D.map_horiz_right]
    exact D.map_congr (by rw [← cell_horiz, cell_whiskerRight]) rfl

/-- The inverse comparison is natural. -/
theorem inv_horiz {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} {f₁ f₂ : x ⟶ x'}
    {g₁ g₂ : y ⟶ y'} {f₁' f₂' : x' ⟶ x''} {g₁' g₂' : y' ⟶ y''} (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂)
    (α' : f₁' ⟶ f₂') (β' : g₁' ⟶ g₂') :
    cell (D.comp f₁ g₁ f₁' g₁').inv ++ (cell (D.map α β) * cell (D.map α' β')) =
      cell (D.map (α ▷ f₁' ≫ f₂ ◁ α') (β ▷ g₁' ≫ g₂ ◁ β')) ++
        cell (D.comp f₂ g₂ f₂' g₂').inv := by
  rw [cell_horiz, ← cell_comp, ← cell_comp]
  congr 1
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact D.comp_natural α β α' β'

/-- The inverse comparisons are associative. -/
theorem inv_assoc {x x' x'' x''' : D.hom i j} {y y' y'' y''' : D.hom j l} (f : x ⟶ x')
    (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') (f'' : x'' ⟶ x''') (g'' : y'' ⟶ y''') :
    cell (D.comp (f ≫ f') (g ≫ g') f'' g'').inv ++
        (cell (D.comp f g f' g').inv * arr (D.box f'' g'')) =
      cell (D.comp f g (f' ≫ f'') (g' ≫ g'')).inv ++
        (arr (D.box f g) * cell (D.comp f' g' f'' g'').inv) := by
  have h := cell_inv (e := whiskerRightIso (D.comp f g f' g') (D.box f'' g'') ≪≫
      D.comp (f ≫ f') (g ≫ g') f'' g'')
    (e' := whiskerLeftIso (D.box f g) (D.comp f' g' f'' g'') ≪≫
      D.comp f g (f' ≫ f'') (g' ≫ g''))
    (by simpa only [Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom, cell_comp,
      cell_whiskerRight, cell_whiskerLeft] using D.comp_assoc f g f' g' f'' g'')
  simpa only [Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, cell_comp,
    cell_whiskerRight, cell_whiskerLeft] using h

/-- The interchange of two 1-morphisms. -/
def interchange {a a' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') (g : b ⟶ b') :
    D.box f (𝟙 b) ≫ D.box (𝟙 a') g ≅ D.box (𝟙 a) g ≫ D.box f (𝟙 b') :=
  eqToIso (by
    rw [dom_eq (D.comp_id_left f (𝟙 b) g), Strict.id_comp, Strict.id_comp, Strict.comp_id]) ≪≫
    (D.comp (𝟙 a) g f (𝟙 b')).symm

/-- The cell of an interchange. -/
theorem cell_interchange {a a' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a') (g : b ⟶ b') :
    cell (D.interchange f g).hom = cell (D.comp (𝟙 a) g f (𝟙 b')).inv := by
  simp only [interchange, Iso.trans_hom, eqToIso.hom, Iso.symm_hom, cell_eqToHom_comp]

/-- The interchange is natural. -/
theorem interchange_natural {a a' : D.hom i j} {b b' : D.hom j l} {f f' : a ⟶ a'} {g g' : b ⟶ b'}
    (η : f ⟶ f') (θ : g ⟶ g') :
    (cell (D.map η (𝟙 (𝟙 b))) * cell (D.map (𝟙 (𝟙 a')) θ)) ++ cell (D.interchange f' g').hom =
      cell (D.interchange f g).hom ++
        (cell (D.map (𝟙 (𝟙 a)) θ) * cell (D.map η (𝟙 (𝟙 b')))) := by
  rw [cell_interchange, cell_interchange, inv_horiz, map_horiz_left]
  congr 1
  exact D.map_congr (by rw [← cell_horiz, arr_id_horiz])
    (by rw [← cell_horiz, ← cell_horiz, horiz_arr_id, arr_id_horiz])

/-- The comparison depends on the 1-morphisms only. -/
theorem inv_congr {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} {f f₁ : x ⟶ x'} {g g₁ : y ⟶ y'}
    {f' f₁' : x' ⟶ x''} {g' g₁' : y' ⟶ y''} (hf : f = f₁) (hg : g = g₁) (hf' : f' = f₁')
    (hg' : g' = g₁') : cell (D.comp f g f' g').inv = cell (D.comp f₁ g₁ f₁' g₁').inv := by
  subst hf hg hf' hg'
  rfl

/-- The inverse comparison is trivial when the second factor on the left is an identity. -/
theorem inv_id_left {x x' : D.hom i j} {y y' y'' : D.hom j l} (f : x ⟶ x') (g : y ⟶ y')
    (g' : y' ⟶ y'') : cell (D.comp f g (𝟙 x') g').inv = arr (D.box f (g ≫ g')) :=
  cell_inv (e' := Iso.refl _) (D.comp_id_left f g g')

/-- The inverse comparison is trivial when the first factor on the right is an identity. -/
theorem inv_id_right {x x' x'' : D.hom i j} {y y' : D.hom j l} (f : x ⟶ x') (f' : x' ⟶ x'')
    (g' : y ⟶ y') : cell (D.comp f (𝟙 y) f' g').inv = arr (D.box (f ≫ f') g') :=
  cell_inv (e' := Iso.refl _) (D.comp_id_right f f' g')

/-- A factor in front of a comparison may be taken out. -/
theorem inv_mul_left {x x' x'' x''' : D.hom i j} {y y' y'' : D.hom j l} (f : x ⟶ x')
    (f' : x' ⟶ x'') (g : y ⟶ y') (f'' : x'' ⟶ x''') (g' : y' ⟶ y'') :
    cell (D.comp (f ≫ f') g f'' g').inv = arr (D.box f (𝟙 y)) * cell (D.comp f' g f'' g').inv := by
  have h := D.inv_assoc f (𝟙 y) f' g f'' g'
  rw [inv_id_right, inv_id_right, ← arr_comp, ← cell_whiskerLeft,
    vert_arr_of (by rw [Strict.id_comp]), arr_vert_of (dom_eq (D.comp_id_right f _ _)).symm] at h
  rw [← cell_whiskerLeft, ← h]
  exact D.inv_congr rfl (Strict.id_comp g).symm rfl rfl

/-- A factor behind a comparison may be taken out. -/
theorem inv_mul_right {x x' x'' : D.hom i j} {y y' y'' y''' : D.hom j l} (f : x ⟶ x')
    (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') (g'' : y'' ⟶ y''') :
    cell (D.comp f g f' (g' ≫ g'')).inv =
      cell (D.comp f g f' g').inv * arr (D.box (𝟙 x'') g'') := by
  have h := D.inv_assoc f g f' g' (𝟙 x'') g''
  rw [inv_id_left, inv_id_left, ← arr_comp, ← cell_whiskerRight,
    vert_arr_of (by rw [Strict.comp_id]), arr_vert_of (dom_eq (D.comp_id_left _ _ g'')).symm] at h
  rw [← cell_whiskerRight, h]
  exact D.inv_congr rfl rfl (Strict.comp_id f').symm rfl

/-- The interchange respects composition on the left. -/
theorem cell_interchange_comp_left {a a' a'' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a')
    (f' : a' ⟶ a'') (g : b ⟶ b') :
    cell (D.interchange (f ≫ f') g).hom =
      (arr (D.box f (𝟙 b)) * cell (D.interchange f' g).hom) ++
        (cell (D.interchange f g).hom * arr (D.box f' (𝟙 b'))) := by
  simp only [cell_interchange]
  have h := D.inv_assoc (𝟙 a) g f (𝟙 b') f' (𝟙 b')
  rw [inv_id_right, ← arr_comp, vert_arr_of (by rw [Strict.comp_id])] at h
  rw [← inv_mul_left, D.inv_congr (f := f ≫ 𝟙 a') (f₁ := 𝟙 a ≫ f) (g₁ := g ≫ 𝟙 b')
    (by rw [Strict.comp_id, Strict.id_comp]) (Strict.comp_id g).symm rfl rfl, h]
  exact D.inv_congr rfl rfl rfl (Strict.comp_id _).symm

/-- The interchange respects composition on the right. -/
theorem cell_interchange_comp_right {a a' : D.hom i j} {b b' b'' : D.hom j l} (f : a ⟶ a')
    (g : b ⟶ b') (g' : b' ⟶ b'') :
    cell (D.interchange f (g ≫ g')).hom =
      (cell (D.interchange f g).hom * arr (D.box (𝟙 a') g')) ++
        (arr (D.box (𝟙 a) g) * cell (D.interchange f g').hom) := by
  simp only [cell_interchange]
  have h := D.inv_assoc (𝟙 a) g (𝟙 a) g' f (𝟙 b'')
  rw [inv_id_left, ← arr_comp, vert_arr_of (by rw [Strict.comp_id])] at h
  rw [← inv_mul_right, D.inv_congr (f₁ := 𝟙 a) (g₁ := g) (f₁' := 𝟙 a ≫ f) (g₁' := g' ≫ 𝟙 b'')
    rfl rfl (Strict.id_comp f).symm (by rw [Strict.comp_id, Strict.id_comp]), ← h]
  exact D.inv_congr (Strict.comp_id _).symm rfl rfl rfl

/-- The product of two isomorphisms. -/
@[simps]
def mapIso {x x' : D.hom i j} {y y' : D.hom j l} {f f' : x ⟶ x'} {g g' : y ⟶ y'} (e : f ≅ f')
    (e' : g ≅ g') : D.box f g ≅ D.box f' g' where
  hom := D.map e.hom e'.hom
  inv := D.map e.inv e'.inv
  hom_inv_id := by rw [← D.map_comp, e.hom_inv_id, e'.hom_inv_id, D.map_id]
  inv_hom_id := by rw [← D.map_comp, e.inv_hom_id, e'.inv_hom_id, D.map_id]

/-- The inverse comparisons of two products. -/
theorem inv_tensor {x x' x'' : D.hom i j} {y y' y'' : D.hom j l} {z z' z'' : D.hom l m}
    (f : x ⟶ x') (g : y ⟶ y') (h : z ⟶ z') (f' : x' ⟶ x'') (g' : y' ⟶ y'') (h' : z' ⟶ z'') :
    cell (D.map (D.comp f g f' g').inv (𝟙 (h ≫ h'))) ++
        cell (D.comp (D.box f g) h (D.box f' g') h').inv =
      cell (D.map (𝟙 (f ≫ f')) (D.comp g h g' h').inv) ++
        cell (D.comp f (D.box g h) f' (D.box g' h')).inv := by
  have e := cell_inv (e := D.comp (D.box f g) h (D.box f' g') h' ≪≫
      D.mapIso (D.comp f g f' g') (Iso.refl (h ≫ h')))
    (e' := D.comp f (D.box g h) f' (D.box g' h') ≪≫
      D.mapIso (Iso.refl (f ≫ f')) (D.comp g h g' h'))
    (by simpa only [Iso.trans_hom, cell_comp, mapIso_hom, Iso.refl_hom] using
      D.comp_tensor f g h f' g' h')
  simpa only [Iso.trans_inv, cell_comp, mapIso_inv, Iso.refl_inv] using e

/-- Products with an object on the left carry an interchange to an interchange. -/
theorem left_interchange (c : D.hom i j) {a a' : D.hom j l} {b b' : D.hom l m} (f : a ⟶ a')
    (g : b ⟶ b') : cell (D.map (𝟙 (𝟙 c)) (D.interchange f g).hom) =
      cell (D.interchange (D.box (𝟙 c) f) g).hom := by
  have h := D.inv_tensor (𝟙 c) (𝟙 a) g (𝟙 c) f (𝟙 b')
  rw [D.map_congr (D.inv_id_left (𝟙 c) (𝟙 a) f) rfl, inv_id_left, ← arr_box,
    arr_vert_of (by rw [dom_eq (D.comp_id_left (𝟙 c) (𝟙 a) f)]),
    vert_arr_of (by rw [Strict.id_comp])] at h
  rw [D.map_congr rfl (D.cell_interchange f g), cell_interchange,
    D.inv_congr (D.box_id c a).symm rfl rfl rfl, h]
  exact D.map_congr (by rw [Strict.id_comp]) rfl

/-- Products with an object on the right carry an interchange to an interchange. -/
theorem right_interchange (c : D.hom l m) {a a' : D.hom i j} {b b' : D.hom j l} (f : a ⟶ a')
    (g : b ⟶ b') : cell (D.map (D.interchange f g).hom (𝟙 (𝟙 c))) =
      cell (D.interchange f (D.box g (𝟙 c))).hom := by
  have h := D.inv_tensor (𝟙 a) g (𝟙 c) f (𝟙 b') (𝟙 c)
  rw [D.map_congr rfl (D.inv_id_right g (𝟙 b') (𝟙 c)), inv_id_right, ← arr_box,
    arr_vert_of (by rw [dom_eq (D.comp_id_right g (𝟙 b') (𝟙 c))]),
    vert_arr_of (by rw [Strict.id_comp])] at h
  rw [D.map_congr (D.cell_interchange f g) rfl, cell_interchange,
    D.inv_congr rfl rfl rfl (D.box_id b' c).symm, ← h]
  exact D.map_congr rfl (by rw [Strict.id_comp])

/-- An object in the middle may be put on either side of an interchange. -/
theorem middle_interchange (c : D.hom j l) {a a' : D.hom i j} {b b' : D.hom l m} (f : a ⟶ a')
    (g : b ⟶ b') : cell (D.interchange (D.box f (𝟙 c)) g).hom =
      cell (D.interchange f (D.box (𝟙 c) g)).hom := by
  have h := D.inv_tensor (𝟙 a) (𝟙 c) g f (𝟙 c) (𝟙 b')
  rw [D.map_congr (D.inv_id_right (𝟙 a) f (𝟙 c)) rfl,
    D.map_congr rfl (D.inv_id_left (𝟙 c) g (𝟙 b')), ← arr_box, ← arr_box,
    arr_vert_of (by rw [dom_eq (D.comp_id_right (𝟙 a) f (𝟙 c))]),
    arr_vert_of (by rw [dom_eq (D.comp_id_left (𝟙 c) g (𝟙 b'))])] at h
  rw [cell_interchange, cell_interchange, D.inv_congr (D.box_id a c).symm rfl rfl rfl, h]
  exact D.inv_congr rfl rfl rfl (D.box_id c b')

/-- The product of objects is associative. -/
theorem tensor_assoc (a : D.hom i j) (b : D.hom j l) (c : D.hom l m) :
    D.tensor (D.tensor a b) c = D.tensor a (D.tensor b c) :=
  (cell_eq_iff.1 (D.map_assoc (𝟙 (𝟙 a)) (𝟙 (𝟙 b)) (𝟙 (𝟙 c)))).1

/-- The linear Gray category of the given products. -/
def toGrayCat : LinearGrayCat.{w, u} k ι where
  hom := D.hom
  unit := D.unit
  tensor := D.tensor
  tensor_assoc := D.tensor_assoc
  unit_tensor a := (cell_eq_iff.1 (D.unit_map (𝟙 (𝟙 a)))).1
  tensor_unit a := (cell_eq_iff.1 (D.map_unit (𝟙 (𝟙 a)))).1
  left := D.left
  right := D.right
  left_unit x y := heq_functor (cell_eq_iff.1 (D.unit_map (𝟙 (𝟙 x)))).1
    (cell_eq_iff.1 (D.unit_map (𝟙 (𝟙 y)))).1 fun α => D.unit_map α
  right_unit x y := heq_functor (cell_eq_iff.1 (D.map_unit (𝟙 (𝟙 x)))).1
    (cell_eq_iff.1 (D.map_unit (𝟙 (𝟙 y)))).1 fun α => D.map_unit α
  left_tensor a b x y := heq_functor (D.tensor_assoc a b x).symm (D.tensor_assoc a b y).symm
    fun α => (D.map_assoc _ _ α).symm.trans (D.map_congr (by rw [D.map_id, D.box_id]) rfl)
  right_tensor a b x y := heq_functor (D.tensor_assoc x a b) (D.tensor_assoc y a b)
    fun α => (D.map_assoc α _ _).trans (D.map_congr rfl (by rw [D.map_id, D.box_id]))
  left_right a b x y := heq_functor (D.tensor_assoc a x b).symm (D.tensor_assoc a y b).symm
    fun α => (D.map_assoc _ α _).symm
  interchange := D.interchange
  interchange_natural_left η g := by
    have h := D.interchange_natural η (𝟙 g)
    rw [D.map_id, D.map_id, ← cell_whiskerRight, ← cell_whiskerLeft, ← cell_comp,
      ← cell_comp] at h
    exact cell_injective h
  interchange_natural_right {_ _ _ _ _ _ _} f {_ _} θ := by
    have h := D.interchange_natural (𝟙 f) θ
    rw [D.map_id, D.map_id, ← cell_whiskerRight, ← cell_whiskerLeft, ← cell_comp,
      ← cell_comp] at h
    exact cell_injective h
  interchange_comp_left f f' g := by
    refine cell_injective ((D.cell_interchange_comp_left f f' g).trans ?_)
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
      eqToHom_trans]
    simp only [↓cell_eqToHom_comp, ↓cell_comp_eqToHom_comp, ↓cell_comp_eqToHom,
      cell_whiskerLeft, cell_whiskerRight]
    rfl
  interchange_comp_right f g g' := by
    refine cell_injective ((D.cell_interchange_comp_right f g g').trans ?_)
    simp only [Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv, eqToHom_trans_assoc,
      eqToHom_trans]
    simp only [↓cell_eqToHom_comp, ↓cell_comp_eqToHom_comp, ↓cell_comp_eqToHom,
      cell_whiskerLeft, cell_whiskerRight]
    rfl
  left_interchange {_ _ _ _} c {_ _ _ _} f g :=
    (cell_eq_iff.1 (D.left_interchange c f g)).2.2.2.2
  right_interchange {_ _ _ _} c {_ _ _ _} f g :=
    (cell_eq_iff.1 (D.right_interchange c f g)).2.2.2.2
  middle_interchange {_ _ _ _} c {_ _ _ _} f g :=
    (cell_eq_iff.1 (D.middle_interchange c f g)).2.2.2.2

end GrayBox

end FurtherProofs.GrayCategories
