import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.Data.Fintype.BigOperators

/-!
# Sums of copies of the unit

Maps out of the unit of a monoidal category have products, which the structure maps of the category
permute. A frame presents an object as a finite sum of copies of the unit, so that maps out of the
object are determined on the points of the frame. Tensor products of framed objects are framed by
the products of points.

## Main definitions

* `FurtherProofs.EmergentFermions.pointMul`: the product of two points.
* `FurtherProofs.EmergentFermions.Frame`: the frames.
* `FurtherProofs.EmergentFermions.Frame.iso`: the isomorphism of a bijection of points.
-/

universe v u

open CategoryTheory MonoidalCategory Limits

namespace FurtherProofs.EmergentFermions

section Points

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] {A B C D A' B' : M}

/-- The product of two points. -/
def pointMul (x : 𝟙_ M ⟶ A) (y : 𝟙_ M ⟶ B) : 𝟙_ M ⟶ A ⊗ B := (λ_ (𝟙_ M)).inv ≫ (x ⊗ₘ y)

variable (x : 𝟙_ M ⟶ A) (y : 𝟙_ M ⟶ B) (z : 𝟙_ M ⟶ C)

@[reassoc (attr := simp)]
theorem pointMul_tensorHom (f : A ⟶ A') (g : B ⟶ B') :
    pointMul x y ≫ (f ⊗ₘ g) = pointMul (x ≫ f) (y ≫ g) := by
  simp [pointMul]

@[reassoc (attr := simp)]
theorem pointMul_whiskerLeft (g : B ⟶ B') : pointMul x y ≫ A ◁ g = pointMul x (y ≫ g) := by
  rw [← id_tensorHom, pointMul_tensorHom, Category.comp_id]

@[reassoc (attr := simp)]
theorem pointMul_whiskerRight (f : A ⟶ A') : pointMul x y ≫ f ▷ B = pointMul (x ≫ f) y := by
  rw [← tensorHom_id, pointMul_tensorHom, Category.comp_id]

@[reassoc (attr := simp)]
theorem pointMul_leftUnitor : pointMul (𝟙 (𝟙_ M)) y ≫ (λ_ B).hom = y := by
  simp [pointMul]

@[reassoc (attr := simp)]
theorem pointMul_rightUnitor : pointMul x (𝟙 (𝟙_ M)) ≫ (ρ_ A).hom = x := by
  simp [pointMul, ← MonoidalCategory.unitors_equal]

@[reassoc (attr := simp)]
theorem comp_leftUnitor_inv : y ≫ (λ_ B).inv = pointMul (𝟙 (𝟙_ M)) y := by
  rw [Iso.comp_inv_eq, pointMul_leftUnitor]

@[reassoc (attr := simp)]
theorem comp_rightUnitor_inv : x ≫ (ρ_ A).inv = pointMul x (𝟙 (𝟙_ M)) := by
  rw [Iso.comp_inv_eq, pointMul_rightUnitor]

@[reassoc (attr := simp)]
theorem pointMul_associator :
    pointMul (pointMul x y) z ≫ (α_ A B C).hom = pointMul x (pointMul y z) := by
  have h : (λ_ (𝟙_ M)).inv ≫ (λ_ (𝟙_ M)).inv ▷ 𝟙_ M ≫ (α_ _ _ _).hom =
      (λ_ (𝟙_ M)).inv ≫ 𝟙_ M ◁ (λ_ (𝟙_ M)).inv := by monoidal
  have h₁ : (λ_ (𝟙_ M)).inv ≫ (x ⊗ₘ y) ⊗ₘ z = (λ_ (𝟙_ M)).inv ▷ 𝟙_ M ≫ ((x ⊗ₘ y) ⊗ₘ z) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  have h₂ : x ⊗ₘ (λ_ (𝟙_ M)).inv ≫ (y ⊗ₘ z) = 𝟙_ M ◁ (λ_ (𝟙_ M)).inv ≫ (x ⊗ₘ (y ⊗ₘ z)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [pointMul, pointMul, pointMul, pointMul, h₁, h₂, Category.assoc, Category.assoc,
    associator_naturality, reassoc_of% h]

@[reassoc (attr := simp)]
theorem pointMul_associator_inv :
    pointMul x (pointMul y z) ≫ (α_ A B C).inv = pointMul (pointMul x y) z := by
  rw [Iso.comp_inv_eq, pointMul_associator]

variable [BraidedCategory M]

@[reassoc (attr := simp)]
theorem pointMul_braiding : pointMul x y ≫ (β_ A B).hom = pointMul y x := by
  rw [pointMul, Category.assoc, BraidedCategory.braiding_naturality, braiding_tensorUnit_left,
    Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.unitors_inv_equal]
  rfl

@[reassoc (attr := simp)]
theorem pointMul_tensorμ (w : 𝟙_ M ⟶ D) :
    pointMul (pointMul x y) (pointMul z w) ≫ tensorμ A B C D =
      pointMul (pointMul x z) (pointMul y w) := by
  simp [tensorμ]

end Points

section Bilinear

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [Preadditive M] [MonoidalPreadditive M]
  {A B : M} {ι : Type*} (s : Finset ι)

theorem pointMul_sum (x : 𝟙_ M ⟶ A) (y : ι → (𝟙_ M ⟶ B)) :
    pointMul x (∑ i ∈ s, y i) = ∑ i ∈ s, pointMul x (y i) := by
  simp only [pointMul, tensor_sum, Preadditive.comp_sum]

theorem sum_pointMul (x : ι → (𝟙_ M ⟶ A)) (y : 𝟙_ M ⟶ B) :
    pointMul (∑ i ∈ s, x i) y = ∑ i ∈ s, pointMul (x i) y := by
  simp only [pointMul, sum_tensor, Preadditive.comp_sum]

variable {k : Type*} [Semiring k] [Linear k M] [MonoidalLinear k M] (r : k) (x : 𝟙_ M ⟶ A)
  (y : 𝟙_ M ⟶ B)

theorem smul_pointMul : pointMul (r • x) y = r • pointMul x y := by
  simp only [pointMul, tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp,
    Linear.comp_smul]

theorem pointMul_smul : pointMul x (r • y) = r • pointMul x y := by
  simp only [pointMul, tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul]

end Bilinear

variable {M : Type u} [Category.{v} M] [MonoidalCategory M] [Preadditive M]

/-- A frame presents an object as a finite sum of copies of the unit. -/
structure Frame (A : M) (ι : Type) [Fintype ι] where
  /-- The points of the frame. -/
  pt (i : ι) : 𝟙_ M ⟶ A
  /-- The coordinates. -/
  coord (i : ι) : A ⟶ 𝟙_ M
  pt_coord (i : ι) : pt i ≫ coord i = 𝟙 (𝟙_ M)
  pt_coord_of_ne {i j : ι} (h : i ≠ j) : pt i ≫ coord j = 0
  total : ∑ i, coord i ≫ pt i = 𝟙 A

attribute [reassoc (attr := simp)] Frame.pt_coord

namespace Frame

variable {A B : M} {ι κ : Type} [Fintype ι] [Fintype κ] (a : Frame A ι) (b : Frame B κ)

include a in
/-- Morphisms are determined on the points of a frame. -/
theorem hom_ext {f g : A ⟶ B} (h : ∀ i, a.pt i ≫ f = a.pt i ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← a.total, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by rw [Category.assoc, Category.assoc, h]

/-- The morphism with given values on the points. -/
def desc (x : ι → (𝟙_ M ⟶ B)) : A ⟶ B := ∑ i, a.coord i ≫ x i

@[reassoc (attr := simp)]
theorem pt_desc (x : ι → (𝟙_ M ⟶ B)) (i : ι) : a.pt i ≫ a.desc x = x i := by
  rw [desc, Preadditive.comp_sum, Finset.sum_eq_single i]
  · rw [a.pt_coord_assoc]
  · intro j _ h
    rw [← Category.assoc, a.pt_coord_of_ne h.symm, zero_comp]
  · exact fun h => (h (Finset.mem_univ i)).elim

/-- The morphism with a given matrix. -/
def matrix {k : Type*} [Semiring k] [Linear k M] (m : ι → κ → k) : A ⟶ B :=
  a.desc fun i => ∑ j, m i j • b.pt j

@[reassoc (attr := simp)]
theorem pt_matrix {k : Type*} [Semiring k] [Linear k M] (m : ι → κ → k) (i : ι) :
    a.pt i ≫ a.matrix b m = ∑ j, m i j • b.pt j :=
  a.pt_desc _ i

/-- The isomorphism of a bijection of the points. -/
@[simps]
def iso (e : ι ≃ κ) : A ≅ B where
  hom := a.desc fun i => b.pt (e i)
  inv := b.desc fun j => a.pt (e.symm j)
  hom_inv_id := a.hom_ext fun i => by simp
  inv_hom_id := b.hom_ext fun j => by simp

/-- The frame of an object isomorphic to the unit. -/
@[simps]
def ofIso (e : 𝟙_ M ≅ A) : Frame A Unit where
  pt _ := e.hom
  coord _ := e.inv
  pt_coord _ := e.hom_inv_id
  pt_coord_of_ne h := (h rfl).elim
  total := by simp

/-- The frame of a sum of copies of the unit. -/
noncomputable def sum (ι : Type) [Fintype ι] [HasBiproduct fun _ : ι => 𝟙_ M] :
    Frame (⨁ fun _ : ι => 𝟙_ M) ι where
  pt := biproduct.ι _
  coord := biproduct.π _
  pt_coord _ := biproduct.ι_π_self _ _
  pt_coord_of_ne h := biproduct.ι_π_ne _ h
  total := biproduct.total

variable [MonoidalPreadditive M]

/-- The frame of a tensor product. -/
@[simps pt]
def tensor : Frame (A ⊗ B) (ι × κ) where
  pt p := pointMul (a.pt p.1) (b.pt p.2)
  coord p := (a.coord p.1 ⊗ₘ b.coord p.2) ≫ (λ_ (𝟙_ M)).hom
  pt_coord p := by simp
  pt_coord_of_ne {p q} h := by
    rw [pointMul_tensorHom_assoc]
    by_cases h₁ : p.1 = q.1
    · rw [b.pt_coord_of_ne fun h₂ => h (Prod.ext h₁ h₂)]
      simp [pointMul]
    · rw [a.pt_coord_of_ne h₁]
      simp [pointMul]
  total := by
    have h (p : ι × κ) : ((a.coord p.1 ⊗ₘ b.coord p.2) ≫ (λ_ (𝟙_ M)).hom) ≫
        pointMul (a.pt p.1) (b.pt p.2) = (a.coord p.1 ≫ a.pt p.1) ⊗ₘ (b.coord p.2 ≫ b.pt p.2) := by
      simp [pointMul]
    simp only [h, Fintype.sum_prod_type, ← tensor_sum, ← sum_tensor, a.total, b.total,
      id_tensorHom_id]

end Frame

end FurtherProofs.EmergentFermions
