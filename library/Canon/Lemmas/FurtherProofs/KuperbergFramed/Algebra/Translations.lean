/-
Products with an element of a Hopf object.
-/
import Canon.Lemmas.Kuperberg.AntipodeUnit

/-!
# Products with an element

The product of a monoid object with an element on the left and on the right, and how it passes
products, morphisms of monoids and the antipode.

## Main definitions

* `FurtherProofs.KuperbergFramed.mulLeft`, `FurtherProofs.KuperbergFramed.mulRight`.

## Main results

* `FurtherProofs.KuperbergFramed.mulRight_antipode`: the antipode reverses the product.
-/

open CategoryTheory MonoidalCategory Kuperberg Opposite FieldTheoryResults.Kuperberg
open scoped MonObj ComonObj HopfObj

universe v u

namespace FurtherProofs.KuperbergFramed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Monoids

variable {H : C} [MonObj H]

/-- The product with a vector on the left. -/
def mulLeft (g : 𝟙_ C ⟶ H) : H ⟶ H := (λ_ H).inv ≫ g ▷ H ≫ μ

/-- The product with a vector on the right. -/
def mulRight (g : 𝟙_ C ⟶ H) : H ⟶ H := (ρ_ H).inv ≫ H ◁ g ≫ μ

/-- A product with a vector on the left can be taken in the first factor. -/
@[reassoc]
theorem mulLeft_whiskerRight_mul (g : 𝟙_ C ⟶ H) : mulLeft g ▷ H ≫ μ = μ ≫ mulLeft g := by
  simp only [mulLeft, comp_whiskerRight, Category.assoc]
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonObj.mul_assoc]
  monoidal

/-- A product with a vector between two factors. -/
@[reassoc]
theorem mulRight_whiskerRight_mul (g : 𝟙_ C ⟶ H) :
    mulRight g ▷ H ≫ μ = H ◁ mulLeft g ≫ μ := by
  simp only [mulLeft, mulRight, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [MonObj.mul_assoc]
  monoidal

/-- A product with a vector on the right can be taken in the last factor. -/
@[reassoc]
theorem whiskerLeft_mulRight_mul (g : 𝟙_ C ⟶ H) : H ◁ mulRight g ≫ μ = μ ≫ mulRight g := by
  simp only [mulRight, whiskerLeft_comp, Category.assoc]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc, MonObj.mul_assoc]
  monoidal

/-- A morphism of monoids after the product with a vector. -/
theorem mulRight_comp (x : 𝟙_ C ⟶ H) (g : H ⟶ H) [IsMonHom g] :
    mulRight x ≫ g = g ≫ mulRight (x ≫ g) := by
  simp only [mulRight, whiskerLeft_comp, Category.assoc]
  rw [IsMonHom.mul_hom, tensorHom_def_assoc, rightUnitor_inv_naturality_assoc,
    whisker_exchange_assoc]

/-- A morphism of monoids after the product with a vector. -/
theorem mulLeft_comp (x : 𝟙_ C ⟶ H) (g : H ⟶ H) [IsMonHom g] :
    mulLeft x ≫ g = g ≫ mulLeft (x ≫ g) := by
  simp only [mulLeft, comp_whiskerRight, Category.assoc]
  rw [IsMonHom.mul_hom, tensorHom_def'_assoc, leftUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc]

/-- The products of the unit with a vector on the two sides. -/
theorem one_mulLeft (g : 𝟙_ C ⟶ H) : η ≫ mulLeft g = η ≫ mulRight g := by
  rw [mulLeft, mulRight, leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, MonObj.mul_one, ← whisker_exchange_assoc, MonObj.one_mul]
  monoidal

/-- The products with vectors on the two sides commute. -/
theorem mulRight_mulLeft (g h : 𝟙_ C ⟶ H) : mulRight g ≫ mulLeft h = mulLeft h ≫ mulRight g := by
  rw [mulRight, Category.assoc, Category.assoc, ← mulLeft_whiskerRight_mul, whisker_exchange_assoc,
    ← rightUnitor_inv_naturality_assoc]

/-- A vector behind the first factor of a product is led past the other factors. -/
theorem tensorHom_mul_mulLeft {R : C} {f f' : H ⟶ H} {m m' : R ⟶ H} {g g₁ g₂ : 𝟙_ C ⟶ H}
    (hf : f ≫ mulLeft g = f' ≫ mulRight g₁) (hm : m ≫ mulLeft g₁ = m' ≫ mulRight g₂) :
    ((f ⊗ₘ m) ≫ μ) ≫ mulLeft g = ((f' ⊗ₘ m') ≫ μ) ≫ mulRight g₂ := by
  have h₁ : (f ⊗ₘ m) ≫ mulLeft g ▷ H = (f' ⊗ₘ m) ≫ mulRight g₁ ▷ H := by
    simp only [← tensorHom_id, tensorHom_comp_tensorHom, hf]
  have h₂ : (f' ⊗ₘ m) ≫ H ◁ mulLeft g₁ = (f' ⊗ₘ m') ≫ H ◁ mulRight g₂ := by
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, hm]
  rw [Category.assoc, Category.assoc, ← mulLeft_whiskerRight_mul, reassoc_of% h₁,
    mulRight_whiskerRight_mul, reassoc_of% h₂, whiskerLeft_mulRight_mul]

/-- The powers of a vector under a morphism of monoids. -/
theorem elementPow_comp (x : 𝟙_ C ⟶ H) (g : H ⟶ H) [IsMonHom g] (n : ℕ) :
    elementPow x n ≫ g = elementPow (x ≫ g) n := by
  induction n with
  | zero => exact IsMonHom.one_hom g
  | succ n ih =>
    rw [elementPow, elementPow, ← ih, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      IsMonHom.mul_hom, Category.assoc]

end Monoids

section Opposite

variable [SymmetricCategory C] {H : C} [HopfObj H]

attribute [local instance] opHopfObj

/-- The product with a vector on the right is a slice in the opposite category. -/
theorem op_mulRight (g : 𝟙_ C ⟶ H) : (mulRight g).op = rightSlice (H := op H) g.op := by
  simp only [mulRight, rightSlice, op_comp, Category.assoc]
  rfl

/-- The product with a vector on the left is a slice in the opposite category. -/
theorem op_mulLeft (g : 𝟙_ C ⟶ H) : (mulLeft g).op = leftSlice (H := op H) g.op := by
  simp only [mulLeft, leftSlice, op_comp, Category.assoc]
  rfl

/-- The antipode reverses the product with a vector. -/
theorem mulRight_antipode (x : 𝟙_ C ⟶ H) : mulRight x ≫ 𝒮 = 𝒮 ≫ mulLeft (x ≫ 𝒮) := by
  refine Quiver.Hom.op_inj ?_
  have h := antipode_comp_rightSlice (H := op H) x.op
  rw [op_comp, op_comp, op_mulRight, op_mulLeft]
  exact h

end Opposite

end FurtherProofs.KuperbergFramed
