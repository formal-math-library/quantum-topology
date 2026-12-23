import Mathlib.Algebra.Algebra.Hom
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Left-normed tensor powers and their endomorphism algebras

For an object `X` of a monoidal category the tensor powers are bracketed to the left:
`lpow X 0 = 𝟙_ C` and `lpow X (m + 1) = lpow X m ⊗ X`. In a linear monoidal category their
endomorphism algebras form a tower, `f ↦ f ▷ X`, and an endomorphism `e` of `X ⊗ X` gives an
endomorphism of `(Y ⊗ X) ⊗ X` for every object `Y`, in particular of `lpow X (m + 2)`.

* `KazhdanWenzl.lpow`: the tensor powers.
* `KazhdanWenzl.whiskerRightAlgHom`: the algebra homomorphism `End Y → End (Y ⊗ X)`.
* `KazhdanWenzl.lastTwoAlgHom`, `KazhdanWenzl.lastTwo`: the algebra homomorphism
  `End (X ⊗ X) → End ((Y ⊗ X) ⊗ X)`, `e ↦ α (Y ◁ e) α⁻¹`.
* `KazhdanWenzl.lastTwo_comm`: it commutes with the image of `End Y`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The iterates of a function `t` on a type, starting from `u`, with the last application
outermost: `iterObj u t 0 = u`, `iterObj u t (m + 1) = t (iterObj u t m)`. -/
@[reducible]
def iterObj {α : Type u} (u : α) (t : α → α) : ℕ → α
  | 0 => u
  | m + 1 => t (iterObj u t m)

/-- The left-normed tensor powers of an object: `lpow X 0 = 𝟙_ C`,
`lpow X (m + 1) = lpow X m ⊗ X`. It is reducible, so that `lpow X (m + 1)` and `lpow X m ⊗ X`
are interchangeable in rewriting. The recursion only sees the unit object and the function
`· ⊗ X` on objects, so that the powers for two monoidal structures with the same tensor product
of objects and the same unit object agree by definition. -/
@[reducible]
def lpow (X : C) (m : ℕ) : C :=
  iterObj (𝟙_ C) (fun Y => Y ⊗ X) m

/-- The zeroth tensor power is the unit object. -/
@[simp]
theorem lpow_zero (X : C) : lpow X 0 = 𝟙_ C :=
  rfl

/-- The next tensor power is the tensor product with `X` on the right. -/
@[simp]
theorem lpow_succ (X : C) (m : ℕ) : lpow X (m + 1) = lpow X m ⊗ X :=
  rfl

/-- The endomorphism `α (Y ◁ e) α⁻¹` of `(Y ⊗ X) ⊗ X` given by an endomorphism `e` of `X ⊗ X`:
`e` placed on the last two factors. -/
def lastTwo {X : C} (e : X ⊗ X ⟶ X ⊗ X) (Y : C) : (Y ⊗ X) ⊗ X ⟶ (Y ⊗ X) ⊗ X :=
  (α_ Y X X).hom ≫ Y ◁ e ≫ (α_ Y X X).inv

/-- Placing on the last two factors respects composition. -/
theorem lastTwo_comp {X : C} (e e' : X ⊗ X ⟶ X ⊗ X) (Y : C) :
    lastTwo (e ≫ e') Y = lastTwo e Y ≫ lastTwo e' Y := by
  simp [lastTwo]

/-- Placing the identity on the last two factors gives the identity. -/
@[simp]
theorem lastTwo_id (X Y : C) : lastTwo (𝟙 (X ⊗ X)) Y = 𝟙 ((Y ⊗ X) ⊗ X) := by
  simp [lastTwo]

/-- An endomorphism placed on the last two factors commutes with morphisms of the first
factor. -/
theorem lastTwo_comm {X : C} (e : X ⊗ X ⟶ X ⊗ X) {Y Y' : C} (f : Y ⟶ Y') :
    (f ▷ X) ▷ X ≫ lastTwo e Y' = lastTwo e Y ≫ (f ▷ X) ▷ X := by
  simp only [lastTwo, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    ← associator_inv_naturality_left]

/-- The canonical isomorphism `lpow X (m + 1) ≅ X ⊗ lpow X m` that moves the first factor of a
left-normed tensor power to the front. -/
def lpowSuccIso (X : C) : ∀ m, lpow X (m + 1) ≅ X ⊗ lpow X m
  | 0 => λ_ X ≪≫ (ρ_ X).symm
  | m + 1 => whiskerRightIso (lpowSuccIso X m) X ≪≫ α_ X (lpow X m) X

/-- The canonical isomorphism at the next level. -/
theorem lpowSuccIso_succ (X : C) (m : ℕ) :
    lpowSuccIso X (m + 1) = whiskerRightIso (lpowSuccIso X m) X ≪≫ α_ X (lpow X m) X :=
  rfl

/-- An endomorphism on the last two factors of `(X ⊗ Y) ⊗ X) ⊗ X` is the same endomorphism on the
last two factors of `(Y ⊗ X) ⊗ X`, tensored with `X` on the left. -/
theorem lastTwo_tensor_left {X : C} (e : X ⊗ X ⟶ X ⊗ X) (Y : C) :
    lastTwo e (X ⊗ Y) ≫ (α_ X Y X).hom ▷ X ≫ (α_ X (Y ⊗ X) X).hom =
      ((α_ X Y X).hom ▷ X ≫ (α_ X (Y ⊗ X) X).hom) ≫ X ◁ lastTwo e Y := by
  simp only [lastTwo]
  monoidal

/-- Moving the first factor to the front takes an endomorphism on the last two factors of
`lpow X (m + 3)` to the same endomorphism on the last two factors of `lpow X (m + 2)`, tensored
with `X` on the left. -/
theorem lastTwo_lpowSuccIso {X : C} (e : X ⊗ X ⟶ X ⊗ X) (m : ℕ) :
    lastTwo e (lpow X (m + 1)) ≫ (lpowSuccIso X (m + 2)).hom =
      (lpowSuccIso X (m + 2)).hom ≫ X ◁ lastTwo e (lpow X m) := by
  have h1 := lastTwo_comm e (lpowSuccIso X m).hom
  have h2 := lastTwo_tensor_left e (lpow X m)
  simp only [lpowSuccIso_succ, Iso.trans_hom, whiskerRightIso_hom, comp_whiskerRight,
    Category.assoc]
  rw [← reassoc_of% h1, h2]
  simp only [Category.assoc]

section Linear

variable (k : Type*) [CommRing k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Tensoring with `X` on the right, as an algebra homomorphism `End Y → End (Y ⊗ X)`. -/
def whiskerRightAlgHom (Y X : C) : End Y →ₐ[k] End (Y ⊗ X) where
  toFun f := f ▷ X
  map_one' := id_whiskerRight Y X
  map_mul' f g := comp_whiskerRight g f X
  map_zero' := MonoidalPreadditive.zero_whiskerRight
  map_add' f g := MonoidalPreadditive.add_whiskerRight (f : Y ⟶ Y) g
  commutes' r := by
    change (r • 𝟙 Y) ▷ X = r • 𝟙 (Y ⊗ X)
    rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight]

/-- The value of `whiskerRightAlgHom`. -/
@[simp]
theorem whiskerRightAlgHom_apply (Y X : C) (f : End Y) :
    whiskerRightAlgHom k Y X f = f ▷ X :=
  rfl

/-- Placing an endomorphism of `X ⊗ X` on the last two factors of `(Y ⊗ X) ⊗ X`, as an algebra
homomorphism. -/
def lastTwoAlgHom (X Y : C) : End (X ⊗ X) →ₐ[k] End ((Y ⊗ X) ⊗ X) where
  toFun e := lastTwo e Y
  map_one' := lastTwo_id X Y
  map_mul' e e' := lastTwo_comp e' e Y
  map_zero' := by
    change lastTwo (0 : X ⊗ X ⟶ X ⊗ X) Y = 0
    simp [lastTwo]
  map_add' e e' := by
    change lastTwo ((e : X ⊗ X ⟶ X ⊗ X) + e') Y = lastTwo e Y + lastTwo e' Y
    rw [lastTwo, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      Preadditive.comp_add]
    rfl
  commutes' r := by
    change lastTwo (r • 𝟙 (X ⊗ X)) Y = r • 𝟙 ((Y ⊗ X) ⊗ X)
    simp [lastTwo, MonoidalLinear.whiskerLeft_smul]

/-- The value of `lastTwoAlgHom`. -/
@[simp]
theorem lastTwoAlgHom_apply (X Y : C) (e : End (X ⊗ X)) :
    lastTwoAlgHom k X Y e = lastTwo e Y :=
  rfl

end Linear

end KazhdanWenzl
