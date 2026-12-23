/-
The cell of a zigzag between two squares, as a composite of functors of two variables.
-/
import Mathlib.CategoryTheory.Products.Basic

/-!
# The zigzag cell of two squares

A square `β` of a coevaluation and a square `ε` of an evaluation, read beside boundaries, give a
2-morphism between boundaries: `β` is put beside the boundary `u`, the triple product is bracketed
the other way, and `ε` closes it. We keep of this only what its laws need: two functors of two
variables on each side, the natural comparison of the two bracketings and the two natural unit
comparisons.

## Main definitions and results

* `FusionFieldTheory.Boundary.SnakeFrame`: the functors and comparisons.
* `FusionFieldTheory.Boundary.SnakeFrame.snake`: the cell of two squares.
* `FusionFieldTheory.Boundary.SnakeFrame.snake_comp_right`, `snake_comp_left`,
  `snake_comp_middle`: it is natural in the three boundaries.
* `FusionFieldTheory.Boundary.SnakeFrame.snake_commute`: it commutes with the endomorphisms of the
  boundary that move through both squares to the same endomorphism of the dual boundary.
-/

open CategoryTheory

namespace FusionFieldTheory.Boundary

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

/-- What the zigzag cell needs: products of boundaries on both sides, closed by the evaluation,
a comparison of the two bracketings and two unit comparisons, all natural. -/
structure SnakeFrame (U : Type u₁) [Category.{v₁} U] (V : Type u₂) [Category.{v₂} V] {X : Type u₃}
    [Category.{v₃} X] {O : Type u₄} [Category.{v₄} O] (c : X) (o : O) where
  /-- The dual boundary beside the boundary. -/
  pairing : V × U ⥤ X
  /-- A boundary beside a pair, closed at the left. -/
  before : U × X ⥤ U
  /-- The boundary beside the dual boundary, closed. -/
  closing : U × V ⥤ O
  /-- A closed pair beside a boundary. -/
  after : O × U ⥤ U
  /-- From one bracketing to the other. -/
  assoc (u : U) (v : V) (w : U) :
    before.obj (u, pairing.obj (v, w)) ⟶ after.obj (closing.obj (u, v), w)
  /-- The comparison of the bracketings is natural. -/
  assoc_naturality {u u' : U} {v v' : V} {w w' : U} (f : u ⟶ u') (g : v ⟶ v') (h : w ⟶ w') :
    before.map (Prod.mkHom f (pairing.map (Prod.mkHom g h))) ≫ assoc u' v' w' =
      assoc u v w ≫ after.map (Prod.mkHom (closing.map (Prod.mkHom f g)) h)
  /-- From a boundary to itself beside the coevaluation, closed. -/
  start (u : U) : u ⟶ before.obj (u, c)
  /-- The comparison with the coevaluation is natural. -/
  start_naturality {u u' : U} (f : u ⟶ u') :
    f ≫ start u' = start u ≫ before.map (Prod.mkHom f (𝟙 c))
  /-- From a boundary beside the closed unit to itself. -/
  finish (w : U) : after.obj (o, w) ⟶ w
  /-- The comparison with the closed unit is natural. -/
  finish_naturality {w w' : U} (h : w ⟶ w') :
    after.map (Prod.mkHom (𝟙 o) h) ≫ finish w' = finish w ≫ h

namespace SnakeFrame

variable {U : Type u₁} [Category.{v₁} U] {V : Type u₂} [Category.{v₂} V] {X : Type u₃}
  [Category.{v₃} X] {O : Type u₄} [Category.{v₄} O] {c : X} {o : O} (F : SnakeFrame U V c o)
  {u u' w w' : U} {v v' : V}

/-- The zigzag cell of a square `β` into a pair and a square `ε` out of a closed pair. -/
def snake (β : c ⟶ F.pairing.obj (v, w)) (ε : F.closing.obj (u, v) ⟶ o) : u ⟶ w :=
  F.start u ≫ F.before.map (Prod.mkHom (𝟙 u) β) ≫ F.assoc u v w ≫
    F.after.map (Prod.mkHom ε (𝟙 w)) ≫ F.finish w

/-- An endomorphism of the last boundary comes out of the cell. -/
theorem snake_comp_right (β : c ⟶ F.pairing.obj (v, w)) (ε : F.closing.obj (u, v) ⟶ o)
    (φ : w ⟶ w') :
    F.snake (β ≫ F.pairing.map (Prod.mkHom (𝟙 v) φ)) ε = F.snake β ε ≫ φ := by
  have h : F.after.map (Prod.mkHom (F.closing.map (Prod.mkHom (𝟙 u) (𝟙 v))) φ) ≫
      F.after.map (Prod.mkHom ε (𝟙 w')) =
      F.after.map (Prod.mkHom ε (𝟙 w)) ≫ F.after.map (Prod.mkHom (𝟙 o) φ) := by
    simp [← Functor.map_comp, ← prod_id]
  have h' : F.before.map (Prod.mkHom (𝟙 u) (β ≫ F.pairing.map (Prod.mkHom (𝟙 v) φ))) =
      F.before.map (Prod.mkHom (𝟙 u) β) ≫
        F.before.map (Prod.mkHom (𝟙 u) (F.pairing.map (Prod.mkHom (𝟙 v) φ))) := by
    simp [← Functor.map_comp]
  simp only [snake, h', Category.assoc, reassoc_of% (F.assoc_naturality (𝟙 u) (𝟙 v) φ),
    reassoc_of% h, F.finish_naturality φ]

/-- An endomorphism of the first boundary comes out of the cell. -/
theorem snake_comp_left (β : c ⟶ F.pairing.obj (v, w)) (ε : F.closing.obj (u, v) ⟶ o)
    (φ : u' ⟶ u) :
    F.snake β (F.closing.map (Prod.mkHom φ (𝟙 v)) ≫ ε) = φ ≫ F.snake β ε := by
  have h : F.before.map (Prod.mkHom φ (𝟙 c)) ≫ F.before.map (Prod.mkHom (𝟙 u) β) =
      F.before.map (Prod.mkHom (𝟙 u') β) ≫
        F.before.map (Prod.mkHom φ (F.pairing.map (Prod.mkHom (𝟙 v) (𝟙 w)))) := by
    simp [← Functor.map_comp, ← prod_id]
  have h' : F.after.map (Prod.mkHom (F.closing.map (Prod.mkHom φ (𝟙 v)) ≫ ε) (𝟙 w)) =
      F.after.map (Prod.mkHom (F.closing.map (Prod.mkHom φ (𝟙 v))) (𝟙 w)) ≫
        F.after.map (Prod.mkHom ε (𝟙 w)) := by
    simp [← Functor.map_comp]
  simp only [snake, h', reassoc_of% (F.start_naturality φ), reassoc_of% h,
    reassoc_of% (F.assoc_naturality φ (𝟙 v) (𝟙 w)), Category.assoc]

/-- An endomorphism of the dual boundary moves from one square to the other. -/
theorem snake_comp_middle (β : c ⟶ F.pairing.obj (v, w)) (ε : F.closing.obj (u, v') ⟶ o)
    (ψ : v ⟶ v') :
    F.snake (β ≫ F.pairing.map (Prod.mkHom ψ (𝟙 w))) ε =
      F.snake β (F.closing.map (Prod.mkHom (𝟙 u) ψ) ≫ ε) := by
  have h : F.before.map (Prod.mkHom (𝟙 u) (β ≫ F.pairing.map (Prod.mkHom ψ (𝟙 w)))) =
      F.before.map (Prod.mkHom (𝟙 u) β) ≫
        F.before.map (Prod.mkHom (𝟙 u) (F.pairing.map (Prod.mkHom ψ (𝟙 w)))) := by
    simp [← Functor.map_comp]
  have h' : F.after.map (Prod.mkHom (F.closing.map (Prod.mkHom (𝟙 u) ψ) ≫ ε) (𝟙 w)) =
      F.after.map (Prod.mkHom (F.closing.map (Prod.mkHom (𝟙 u) ψ)) (𝟙 w)) ≫
        F.after.map (Prod.mkHom ε (𝟙 w)) := by
    simp [← Functor.map_comp]
  simp only [snake, h, h', Category.assoc, reassoc_of% (F.assoc_naturality (𝟙 u) ψ (𝟙 w))]

/-- An endomorphism of the boundary that moves through both squares to one endomorphism of the
dual boundary commutes with the cell. -/
theorem snake_commute (β : c ⟶ F.pairing.obj (v, u)) (ε : F.closing.obj (u, v) ⟶ o)
    {χ : u ⟶ u} {ψ : v ⟶ v}
    (hβ : β ≫ F.pairing.map (Prod.mkHom ψ (𝟙 u)) = β ≫ F.pairing.map (Prod.mkHom (𝟙 v) χ))
    (hε : F.closing.map (Prod.mkHom (𝟙 u) ψ) ≫ ε = F.closing.map (Prod.mkHom χ (𝟙 v)) ≫ ε) :
    χ ≫ F.snake β ε = F.snake β ε ≫ χ := by
  rw [← F.snake_comp_left, ← hε, ← F.snake_comp_middle, hβ, F.snake_comp_right]

end SnakeFrame

end FusionFieldTheory.Boundary
