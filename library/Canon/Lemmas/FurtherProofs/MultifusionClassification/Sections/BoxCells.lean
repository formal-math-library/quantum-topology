import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Functors
import Canon.Lemmas.FurtherProofs.UniversalMonoid.Cells

/-!
# Products in a linear Gray category and the universal monoid of 2-morphisms

Products with a 1-morphism act on the universal monoids of 2-morphisms by homomorphisms, so that the
laws of products and of their comparison become equations between words.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs

open Cells
open GrayCategories (GrayBox)

namespace Cells

variable {k : Type w} [Field k]

/-- 2-morphisms that are equal with their ends have the same element. -/
theorem cell_of_cell {B : Type*} [Bicategory B] {a b a' b' : B} {f g : a ⟶ b} {f' g' : a' ⟶ b'}
    {η : f ⟶ g} {η' : f' ⟶ g'} (h : GrayCategories.cell η = GrayCategories.cell η') :
    cell η = cell η' := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := GrayCategories.cell_eq_iff.1 h
  exact cell_heq h₁ h₂ h₃ h₄ h₅

variable {ι : Type} (G : GrayBox.{w, u} k ι) {i j l m : ι}

/-- Products with a 1-morphism on the left, as a homomorphism. -/
def boxLeft {x x' : G.hom i j} (f : x ⟶ x') : Cells (G.hom j l) →* Cells (G.hom i l) :=
  lift (fun β => cell (G.map (𝟙 f) β))
    (fun β β' => by rw [← cell_comp, ← G.map_comp, Category.comp_id])
    (fun g => by rw [G.map_id, cell_id])

/-- Products with a 1-morphism on the right, as a homomorphism. -/
def boxRight {y y' : G.hom j l} (g : y ⟶ y') : Cells (G.hom i j) →* Cells (G.hom i l) :=
  lift (fun α => cell (G.map α (𝟙 g)))
    (fun α α' => by rw [← cell_comp, ← G.map_comp, Category.comp_id])
    (fun f => by rw [G.map_id, cell_id])

variable {x x' x'' x₃ : G.hom i j} {y y' y'' y₃ : G.hom j l}

theorem boxLeft_cell (f : x ⟶ x') {g g' : y ⟶ y'} (β : g ⟶ g') :
    boxLeft G f (cell β) = cell (G.map (𝟙 f) β) := rfl

theorem boxRight_cell (g : y ⟶ y') {f f' : x ⟶ x'} (α : f ⟶ f') :
    boxRight G g (cell α) = cell (G.map α (𝟙 g)) := rfl

theorem cell_map {f f' : x ⟶ x'} {g g' : y ⟶ y'} (α : f ⟶ f') (β : g ⟶ g') :
    cell (G.map α β) = boxRight G g (cell α) * boxLeft G f' (cell β) := by
  rw [boxLeft_cell, boxRight_cell, ← cell_comp, ← G.map_comp, Category.comp_id, Category.id_comp]

/-- The element of the comparison of products with composition. -/
def boxComp (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'') : Cells (G.hom i l) :=
  cell (G.comp f g f' g').hom

theorem boxComp_natural {f₁ f₂ : x ⟶ x'} {g₁ g₂ : y ⟶ y'} {f₁' f₂' : x' ⟶ x''} {g₁' g₂' : y' ⟶ y''}
    (α : f₁ ⟶ f₂) (β : g₁ ⟶ g₂) (α' : f₁' ⟶ f₂') (β' : g₁' ⟶ g₂') :
    right (G.box f₁' g₁') (cell (G.map α β)) * left (G.box f₂ g₂) (cell (G.map α' β')) *
        boxComp G f₂ g₂ f₂' g₂' =
      boxComp G f₁ g₁ f₁' g₁' * cell (G.map (α ▷ f₁' ≫ f₂ ◁ α') (β ▷ g₁' ≫ g₂ ◁ β')) := by
  rw [boxComp, boxComp, right_cell, left_cell, ← cell_comp, ← cell_comp, ← cell_comp,
    ← G.comp_natural]

variable (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'')

/-- The comparison is natural in the first factors. -/
theorem boxComp_right {f₁ : x ⟶ x'} {g₁ : y ⟶ y'} (α : f ⟶ f₁) (β : g ⟶ g₁) :
    right (G.box f' g') (cell (G.map α β)) * boxComp G f₁ g₁ f' g' =
      boxComp G f g f' g' * cell (G.map (α ▷ f') (β ▷ g')) := by
  have h := boxComp_natural G α β (𝟙 f') (𝟙 g')
  rwa [G.map_id, cell_id, map_one, mul_one, whiskerLeft_id, whiskerLeft_id, Category.comp_id,
    Category.comp_id] at h

/-- The comparison is natural in the second factors. -/
theorem boxComp_left {f₁' : x' ⟶ x''} {g₁' : y' ⟶ y''} (α : f' ⟶ f₁') (β : g' ⟶ g₁') :
    left (G.box f g) (cell (G.map α β)) * boxComp G f g f₁' g₁' =
      boxComp G f g f' g' * cell (G.map (f ◁ α) (g ◁ β)) := by
  have h := boxComp_natural G (𝟙 f) (𝟙 g) α β
  rwa [G.map_id, cell_id, map_one, one_mul, id_whiskerRight, id_whiskerRight, Category.id_comp,
    Category.id_comp] at h

/-- The comparison is associative. -/
theorem boxComp_assoc (f'' : x'' ⟶ x₃) (g'' : y'' ⟶ y₃) :
    right (G.box f'' g'') (boxComp G f g f' g') * boxComp G (f ≫ f') (g ≫ g') f'' g'' =
      left (G.box f g) (boxComp G f' g' f'' g'') * boxComp G f g (f' ≫ f'') (g' ≫ g'') := by
  have h := G.comp_assoc f g f' g' f'' g''
  rw [← GrayCategories.cell_whiskerRight, ← GrayCategories.cell_whiskerLeft,
    ← GrayCategories.cell_comp, ← GrayCategories.cell_comp] at h
  have h := cell_of_cell h
  rwa [cell_comp, cell_comp, ← left_cell, ← right_cell] at h

theorem boxComp_id_left : boxComp G f g (𝟙 x') g' = 1 :=
  (cell_of_cell (G.comp_id_left f g g')).trans (cell_id _)

theorem boxComp_id_right : boxComp G f (𝟙 y') f' g' = 1 :=
  (cell_of_cell (G.comp_id_right f f' g')).trans (cell_id _)

/-- The comparison does not depend on the names of the ends. -/
theorem boxComp_congr {a a' a'' : G.hom i j} {b b' b'' : G.hom j l} {p : a ⟶ a'} {q : b ⟶ b'}
    {p' : a' ⟶ a''} {q' : b' ⟶ b''} (hx : x = a) (hx' : x' = a') (hx'' : x'' = a'') (hy : y = b)
    (hy' : y' = b') (hy'' : y'' = b'') (hf : f ≍ p) (hg : g ≍ q) (hf' : f' ≍ p') (hg' : g' ≍ q') :
    boxComp G f g f' g' = boxComp G p q p' q' := by
  subst hx hx' hx'' hy hy' hy''
  rw [eq_of_heq hf, eq_of_heq hg, eq_of_heq hf', eq_of_heq hg']

theorem boxLeft_heq {a a' : G.hom i j} {p : a ⟶ a'} (hx : x = a) (hx' : x' = a') (h : f ≍ p) :
    boxLeft (l := l) G f = boxLeft G p := by
  subst hx hx'; rw [eq_of_heq h]

theorem boxRight_heq {b b' : G.hom j l} {q : b ⟶ b'} (hy : y = b) (hy' : y' = b') (h : g ≍ q) :
    boxRight (i := i) G g = boxRight G q := by
  subst hy hy'; rw [eq_of_heq h]

section Tensor

variable {z z' z'' : G.hom l m} (h : z ⟶ z') (h' : z' ⟶ z'')

theorem boxLeft_unit (a : Cells (G.hom i j)) : boxLeft G (𝟙 (G.unit i)) a = a := by
  refine DFunLike.congr_fun (hom_ext (ψ := MonoidHom.id _) fun α => ?_) a
  exact cell_of_cell (G.unit_map α)

theorem boxRight_unit (a : Cells (G.hom i j)) : boxRight G (𝟙 (G.unit j)) a = a := by
  refine DFunLike.congr_fun (hom_ext (ψ := MonoidHom.id _) fun α => ?_) a
  exact cell_of_cell (G.map_unit α)

/-- The comparison is compatible with products of three factors. -/
theorem boxComp_tensor :
    boxComp G (G.box f g) h (G.box f' g') h' * boxRight G (h ≫ h') (boxComp G f g f' g') =
      boxComp G f (G.box g h) f' (G.box g' h') * boxLeft G (f ≫ f') (boxComp G g h g' h') := by
  have e := G.comp_tensor f g h f' g' h'
  rw [← GrayCategories.cell_comp, ← GrayCategories.cell_comp] at e
  have e := cell_of_cell e
  rwa [cell_comp, cell_comp, ← boxLeft_cell, ← boxRight_cell] at e

end Tensor

end Cells

end FurtherProofs
