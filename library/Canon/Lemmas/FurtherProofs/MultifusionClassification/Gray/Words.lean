/-
The laws of a linear Gray category as equations between words of 2-morphisms.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Sections.Functors

/-!
# Linear Gray categories and the universal monoid of 2-morphisms

Tensor products with an object and interchanges of a linear Gray category as elements of the
universal monoids of its 2-morphisms, in which no equality of ends has to be mentioned.

## Main definitions

* `Cells.tensorLeft D a`, `Cells.tensorRight D b`: tensoring with an object.
* `Cells.cross D f g`, `Cells.crossInv D f g`: the elements of the interchange and of its inverse.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.Cells

variable {k : Type w} [Field k] {ι : Type} (D : LinearGrayCat.{w, u} k ι) {i j l m : ι}

/-- Tensoring with an object on the left. -/
abbrev tensorLeft (a : D.hom i j) : Cells (D.hom j l) →* Cells (D.hom i l) := mapFun (D.left a)

/-- Tensoring with an object on the right. -/
abbrev tensorRight (b : D.hom j l) : Cells (D.hom i j) →* Cells (D.hom i l) := mapFun (D.right b)

/-- Tensoring on the left is associative. -/
theorem tensorLeft_tensor (a : D.hom i j) (b : D.hom j l) (x : Cells (D.hom l m)) :
    tensorLeft D (D.tensor a b) x = tensorLeft D a (tensorLeft D b x) := by
  have h : tensorLeft (l := m) D (D.tensor a b) = (tensorLeft D a).comp (tensorLeft D b) :=
    hom_ext fun η => (cell_of_cell (GrayCategories.cell_left_tensor D a b η)).symm
  exact DFunLike.congr_fun h x

/-- Tensoring on the right is associative. -/
theorem tensorRight_tensor (a : D.hom j l) (b : D.hom l m) (x : Cells (D.hom i j)) :
    tensorRight D (D.tensor a b) x = tensorRight D b (tensorRight D a x) := by
  have h : tensorRight (i := i) D (D.tensor a b) = (tensorRight D b).comp (tensorRight D a) :=
    hom_ext fun η => (cell_of_cell (GrayCategories.cell_right_tensor D a b η)).symm
  exact DFunLike.congr_fun h x

/-- Tensoring on the left commutes with tensoring on the right. -/
theorem tensorLeft_tensorRight (a : D.hom i j) (b : D.hom l m) (x : Cells (D.hom j l)) :
    tensorLeft D a (tensorRight D b x) = tensorRight D b (tensorLeft D a x) := by
  have h : (tensorLeft D a).comp (tensorRight D b) = (tensorRight D b).comp (tensorLeft D a) :=
    hom_ext fun η => cell_of_cell (GrayCategories.cell_left_right D a b η)
  exact DFunLike.congr_fun h x

/-- Tensoring on the left with a unit changes nothing. -/
theorem tensorLeft_unit (x : Cells (D.hom i j)) : tensorLeft D (D.unit i) x = x := by
  have h : tensorLeft (l := j) D (D.unit i) = MonoidHom.id _ := hom_ext fun {a b _ _} η =>
    cell_of_cell (GrayCategories.cell_functor (D.unit_tensor a) (D.unit_tensor b)
      (D.left_unit a b) η)
  exact DFunLike.congr_fun h x

/-- Tensoring on the right with a unit changes nothing. -/
theorem tensorRight_unit (x : Cells (D.hom i j)) : tensorRight D (D.unit j) x = x := by
  have h : tensorRight (i := i) D (D.unit j) = MonoidHom.id _ := hom_ext fun {a b _ _} η =>
    cell_of_cell (GrayCategories.cell_functor (D.tensor_unit a) (D.tensor_unit b)
      (D.right_unit a b) η)
  exact DFunLike.congr_fun h x

section

variable {a a' a'' : D.hom i j} {b b' b'' : D.hom j l}

/-- The element of the interchange. -/
def cross (f : a ⟶ a') (g : b ⟶ b') : Cells (D.hom i l) := cell (D.interchange f g).hom

/-- The element of the inverse of the interchange. -/
def crossInv (f : a ⟶ a') (g : b ⟶ b') : Cells (D.hom i l) := cell (D.interchange f g).inv

/-- An interchange followed by its inverse is trivial. -/
theorem cross_mul_crossInv (f : a ⟶ a') (g : b ⟶ b') : cross D f g * crossInv D f g = 1 := by
  rw [cross, crossInv, ← cell_comp, Iso.hom_inv_id, cell_id]

/-- An inverse interchange followed by the interchange is trivial. -/
theorem crossInv_mul_cross (f : a ⟶ a') (g : b ⟶ b') : crossInv D f g * cross D f g = 1 := by
  rw [cross, crossInv, ← cell_comp, Iso.inv_hom_id, cell_id]

/-- The interchange is natural in the first 1-morphism. -/
theorem cross_natural_left {f f' : a ⟶ a'} (η : f ⟶ f') (g : b ⟶ b') :
    right (((D.left a').map b b').obj g) (tensorRight D b (cell η)) * cross D f' g =
      cross D f g * left (((D.left a).map b b').obj g) (tensorRight D b' (cell η)) := by
  rw [mapFun_cell, mapFun_cell, right_cell, left_cell, cross, cross, ← cell_comp, ← cell_comp,
    D.interchange_natural_left]

/-- The interchange is natural in the second 1-morphism. -/
theorem cross_natural_right (f : a ⟶ a') {g g' : b ⟶ b'} (θ : g ⟶ g') :
    left (((D.right b).map a a').obj f) (tensorLeft D a' (cell θ)) * cross D f g' =
      cross D f g * right (((D.right b').map a a').obj f) (tensorLeft D a (cell θ)) := by
  rw [mapFun_cell, mapFun_cell, right_cell, left_cell, cross, cross, ← cell_comp, ← cell_comp,
    D.interchange_natural_right]

/-- The interchange respects composition of the first 1-morphisms. -/
theorem cross_comp_left (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') :
    cross D (f ≫ f') g = left (((D.right b).map a a').obj f) (cross D f' g) *
      right (((D.right b').map a' a'').obj f') (cross D f g) := by
  rw [cross, D.interchange_comp_left]
  simp only [cell_comp, cell_eqToHom, cell_associator_hom, cell_associator_inv, one_mul, mul_one,
    cross, left_cell, right_cell]

/-- The interchange respects composition of the second 1-morphisms. -/
theorem cross_comp_right (f : a ⟶ a') (g : b ⟶ b') (g' : b' ⟶ b'') :
    cross D f (g ≫ g') = right (((D.left a').map b' b'').obj g') (cross D f g) *
      left (((D.left a).map b b').obj g) (cross D f g') := by
  rw [cross, D.interchange_comp_right]
  simp only [cell_comp, cell_eqToHom, cell_associator_hom, cell_associator_inv, one_mul, mul_one,
    cross, left_cell, right_cell]

/-- The interchange with an identity on the left is trivial. -/
theorem cross_id_left (a : D.hom i j) (g : b ⟶ b') : cross D (𝟙 a) g = 1 :=
  (cell_of_cell (GrayCategories.cell_interchange_id_left D a g)).trans (cell_id _)

/-- The interchange with an identity on the right is trivial. -/
theorem cross_id_right (f : a ⟶ a') (b : D.hom j l) : cross D f (𝟙 b) = 1 :=
  (cell_of_cell (GrayCategories.cell_interchange_id_right D f b)).trans (cell_id _)

/-- Tensoring on the left preserves interchanges. -/
theorem tensorLeft_cross (c : D.hom m i) (f : a ⟶ a') (g : b ⟶ b') :
    tensorLeft D c (cross D f g) = cross D (((D.left c).map a a').obj f) g :=
  cell_of_cell (GrayCategories.cell_left_interchange D c f g)

/-- Tensoring on the right preserves interchanges. -/
theorem tensorRight_cross (c : D.hom l m) (f : a ⟶ a') (g : b ⟶ b') :
    tensorRight D c (cross D f g) = cross D f (((D.right c).map b b').obj g) :=
  cell_of_cell (GrayCategories.cell_right_interchange D c f g)

/-- The inverse interchange is natural in the first 1-morphism. -/
theorem crossInv_natural_left {f f' : a ⟶ a'} (η : f ⟶ f') (g : b ⟶ b') :
    left (((D.left a).map b b').obj g) (tensorRight D b' (cell η)) * crossInv D f' g =
      crossInv D f g * right (((D.left a').map b b').obj g) (tensorRight D b (cell η)) := by
  have h := congrArg (fun t => crossInv D f g * t * crossInv D f' g) (cross_natural_left D η g)
  simpa only [mul_assoc, cross_mul_crossInv, mul_one, ← mul_assoc (crossInv D f g) (cross D f g),
    crossInv_mul_cross, one_mul] using h.symm

/-- The inverse interchange is natural in the second 1-morphism. -/
theorem crossInv_natural_right (f : a ⟶ a') {g g' : b ⟶ b'} (θ : g ⟶ g') :
    right (((D.right b').map a a').obj f) (tensorLeft D a (cell θ)) * crossInv D f g' =
      crossInv D f g * left (((D.right b).map a a').obj f) (tensorLeft D a' (cell θ)) := by
  have h := congrArg (fun t => crossInv D f g * t * crossInv D f g') (cross_natural_right D f θ)
  simpa only [mul_assoc, cross_mul_crossInv, mul_one, ← mul_assoc (crossInv D f g) (cross D f g),
    crossInv_mul_cross, one_mul] using h.symm

/-- The inverse interchange respects composition of the first 1-morphisms. -/
theorem crossInv_comp_left (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b') :
    crossInv D (f ≫ f') g = right (((D.right b').map a' a'').obj f') (crossInv D f g) *
      left (((D.right b).map a a').obj f) (crossInv D f' g) := by
  refine left_inv_eq_right_inv (crossInv_mul_cross D _ _) ?_
  rw [cross_comp_left, mul_assoc, ← mul_assoc (right _ _) (right _ _), ← map_mul,
    cross_mul_crossInv, map_one, one_mul, ← map_mul, cross_mul_crossInv, map_one]

/-- The inverse interchange respects composition of the second 1-morphisms. -/
theorem crossInv_comp_right (f : a ⟶ a') (g : b ⟶ b') (g' : b' ⟶ b'') :
    crossInv D f (g ≫ g') = left (((D.left a).map b b').obj g) (crossInv D f g') *
      right (((D.left a').map b' b'').obj g') (crossInv D f g) := by
  refine left_inv_eq_right_inv (crossInv_mul_cross D _ _) ?_
  rw [cross_comp_right, mul_assoc, ← mul_assoc (left _ _) (left _ _), ← map_mul,
    cross_mul_crossInv, map_one, one_mul, ← map_mul, cross_mul_crossInv, map_one]

/-- The inverse interchange with an identity on the left is trivial. -/
theorem crossInv_id_left (a : D.hom i j) (g : b ⟶ b') : crossInv D (𝟙 a) g = 1 := by
  rw [← cross_mul_crossInv D (𝟙 a) g, cross_id_left, one_mul]

/-- The inverse interchange with an identity on the right is trivial. -/
theorem crossInv_id_right (f : a ⟶ a') (b : D.hom j l) : crossInv D f (𝟙 b) = 1 := by
  rw [← cross_mul_crossInv D f (𝟙 b), cross_id_right, one_mul]

/-- Tensoring on the left preserves inverse interchanges. -/
theorem tensorLeft_crossInv (c : D.hom m i) (f : a ⟶ a') (g : b ⟶ b') :
    tensorLeft D c (crossInv D f g) = crossInv D (((D.left c).map a a').obj f) g := by
  refine left_inv_eq_right_inv ?_ (cross_mul_crossInv D _ g)
  rw [← tensorLeft_cross, ← map_mul, crossInv_mul_cross, map_one]

/-- Tensoring on the right preserves inverse interchanges. -/
theorem tensorRight_crossInv (c : D.hom l m) (f : a ⟶ a') (g : b ⟶ b') :
    tensorRight D c (crossInv D f g) = crossInv D f (((D.right c).map b b').obj g) := by
  refine left_inv_eq_right_inv ?_ (cross_mul_crossInv D f _)
  rw [← tensorRight_cross, ← map_mul, crossInv_mul_cross, map_one]

end

/-- An object in the middle of an interchange may be tensored onto either side. -/
theorem cross_middle (c : D.hom j l) {a a' : D.hom i j} {b b' : D.hom l m} (f : a ⟶ a')
    (g : b ⟶ b') : cross D (((D.right c).map a a').obj f) g =
      cross D f (((D.left c).map b b').obj g) :=
  cell_of_cell (GrayCategories.cell_middle_interchange D c f g)

/-- An object in the middle of an inverse interchange may be tensored onto either side. -/
theorem crossInv_middle (c : D.hom j l) {a a' : D.hom i j} {b b' : D.hom l m} (f : a ⟶ a')
    (g : b ⟶ b') : crossInv D (((D.right c).map a a').obj f) g =
      crossInv D f (((D.left c).map b b').obj g) := by
  refine left_inv_eq_right_inv ?_ (cross_mul_crossInv D f _)
  rw [← cross_middle, crossInv_mul_cross]

end FurtherProofs.Cells
