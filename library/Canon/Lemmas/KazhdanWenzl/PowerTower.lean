import Canon.Lemmas.KazhdanWenzl.TensorPower
import Canon.Lemmas.KazhdanWenzl.TowerRecursion
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The tower of endomorphism algebras of the tensor powers

Let `X` be an object of a linear monoidal category over a field and `e` an idempotent
endomorphism of `X ⊗ X`. The endomorphism algebras `End (lpow X m)` of the left-normed tensor
powers form a tower in the sense of `KazhdanWenzl.Tower`: the inclusions are `f ↦ f ▷ X`, the
idempotent of level `m + 2` is `e` on the last two factors, and the partial traces are given
from outside. The relation between neighbouring idempotents is needed on `(X ⊗ X) ⊗ X` only:

* `KazhdanWenzl.lastThreeAlgHom`: the algebra homomorphism
  `End ((X ⊗ X) ⊗ X) → End (((Y ⊗ X) ⊗ X) ⊗ X)` that places an endomorphism on the last three
  factors;
* `KazhdanWenzl.lastThree_whiskerRight`, `KazhdanWenzl.lastThree_lastTwo`: it sends `e ▷ X` and
  `α (X ◁ e) α⁻¹` to the two neighbouring idempotents of a level;
* `KazhdanWenzl.powerTower`: the tower.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The isomorphism `((Y ⊗ X) ⊗ X) ⊗ X ≅ Y ⊗ ((X ⊗ X) ⊗ X)` that splits off the last three
factors. -/
def lastThreeIso (X Y : C) : ((Y ⊗ X) ⊗ X) ⊗ X ≅ Y ⊗ ((X ⊗ X) ⊗ X) :=
  whiskerRightIso (α_ Y X X) X ≪≫ α_ Y (X ⊗ X) X

/-- An endomorphism of `(X ⊗ X) ⊗ X` placed on the last three factors of
`((Y ⊗ X) ⊗ X) ⊗ X`. -/
def lastThree {X : C} (f : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X) (Y : C) :
    ((Y ⊗ X) ⊗ X) ⊗ X ⟶ ((Y ⊗ X) ⊗ X) ⊗ X :=
  (lastThreeIso X Y).hom ≫ Y ◁ f ≫ (lastThreeIso X Y).inv

/-- On the last three factors, `e ▷ X` is `e` on the last two factors of `(Y ⊗ X) ⊗ X`,
tensored with `X`. -/
theorem lastThree_whiskerRight {X : C} (e : X ⊗ X ⟶ X ⊗ X) (Y : C) :
    lastThree (e ▷ X) Y = lastTwo e Y ▷ X := by
  simp only [lastThree, lastThreeIso, lastTwo, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  monoidal

/-- On the last three factors, `α (X ◁ e) α⁻¹` is `e` on the last two factors of
`((Y ⊗ X) ⊗ X) ⊗ X`. -/
theorem lastThree_lastTwo {X : C} (e : X ⊗ X ⟶ X ⊗ X) (Y : C) :
    lastThree ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) Y = lastTwo e (Y ⊗ X) := by
  simp only [lastThree, lastThreeIso, lastTwo, Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom,
    whiskerRightIso_inv]
  monoidal

section Linear

variable (k : Type*) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Placing an endomorphism of `(X ⊗ X) ⊗ X` on the last three factors, as an algebra
homomorphism. -/
def lastThreeAlgHom (X Y : C) : End ((X ⊗ X) ⊗ X) →ₐ[k] End (((Y ⊗ X) ⊗ X) ⊗ X) where
  toFun f := lastThree f Y
  map_one' := by
    change lastThree (𝟙 ((X ⊗ X) ⊗ X)) Y = 𝟙 _
    simp [lastThree]
  map_mul' f g := by
    change lastThree (g ≫ f) Y = lastThree g Y ≫ lastThree f Y
    simp [lastThree]
  map_zero' := by
    change lastThree (0 : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X) Y = 0
    simp [lastThree]
  map_add' f g := by
    change lastThree ((f : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X) + g) Y = lastThree f Y + lastThree g Y
    rw [lastThree, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
      Preadditive.comp_add]
    rfl
  commutes' r := by
    change lastThree (r • 𝟙 ((X ⊗ X) ⊗ X)) Y = r • 𝟙 _
    simp [lastThree, MonoidalLinear.whiskerLeft_smul]

/-- The relation `P Q P - τ P = Q P Q - τ Q` between the two copies of `e` on `(X ⊗ X) ⊗ X`
gives the same relation between `e` on the last two factors of `(Y ⊗ X) ⊗ X`, tensored with
`X`, and `e` on the last two factors of `((Y ⊗ X) ⊗ X) ⊗ X`. -/
theorem lastTwo_braid {X : C} (e : X ⊗ X ⟶ X ⊗ X) (τ : k)
    (hbraid : e ▷ X ≫ ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) ≫ e ▷ X - τ • e ▷ X =
      ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) ≫ e ▷ X ≫
        ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) - τ • ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv))
    (Y : C) :
    lastTwo e Y ▷ X ≫ lastTwo e (Y ⊗ X) ≫ lastTwo e Y ▷ X - τ • lastTwo e Y ▷ X =
      lastTwo e (Y ⊗ X) ≫ lastTwo e Y ▷ X ≫ lastTwo e (Y ⊗ X) - τ • lastTwo e (Y ⊗ X) := by
  have hcomp : ∀ f g : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X,
      lastThree (f ≫ g) Y = lastThree f Y ≫ lastThree g Y := fun f g => by simp [lastThree]
  have hsub : ∀ f g : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X,
      lastThree (f - g) Y = lastThree f Y - lastThree g Y := fun f g =>
    map_sub (lastThreeAlgHom k X Y) f g
  have hsmul : ∀ (c : k) (f : (X ⊗ X) ⊗ X ⟶ (X ⊗ X) ⊗ X),
      lastThree (c • f) Y = c • lastThree f Y := fun c f =>
    map_smul (lastThreeAlgHom k X Y) c f
  have h := congrArg (fun f => lastThree f Y) hbraid
  simp only [hsub, hsmul, hcomp, lastThree_whiskerRight, lastThree_lastTwo] at h
  exact h

/-- **The tower of the tensor powers.** For an idempotent `e` of `X ⊗ X` whose two copies
`P = e ▷ X` and `Q = α (X ◁ e) α⁻¹` on `(X ⊗ X) ⊗ X` satisfy `P Q P - τ P = Q P Q - τ Q`, and
maps `E Y : End (Y ⊗ X) → End Y` that are linear over `End Y` on both sides, send the identity
to `d` and `e` on the last two factors of `(Y ⊗ X) ⊗ X` to `η`, the endomorphism algebras of the
left-normed tensor powers of `X` form a tower. -/
def powerTower (X : C) (e : X ⊗ X ⟶ X ⊗ X) (he : e ≫ e = e) (τ : k)
    (hbraid : e ▷ X ≫ ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) ≫ e ▷ X - τ • e ▷ X =
      ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) ≫ e ▷ X ≫
        ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv) - τ • ((α_ X X X).hom ≫ X ◁ e ≫ (α_ X X X).inv))
    (E : ∀ Y : C, End (Y ⊗ X) →ₗ[k] End Y)
    (hE : ∀ (Y : C) (a c : End Y) (f : End (Y ⊗ X)),
      E Y (whiskerRightAlgHom k Y X a * f * whiskerRightAlgHom k Y X c) = a * E Y f * c)
    (d η : k) (hE1 : ∀ Y : C, E Y 1 = d • (1 : End Y))
    (hEe : ∀ Y : C, E (Y ⊗ X) (lastTwo e Y) = η • (1 : End (Y ⊗ X))) :
    Tower k (fun m => End (lpow X m)) where
  ι m := whiskerRightAlgHom k (lpow X m) X
  e m := lastTwo e (lpow X m)
  E m := E (lpow X m)
  τ := τ
  η := η
  d := d
  e_mul_self m := by
    change lastTwo e (lpow X m) ≫ lastTwo e (lpow X m) = lastTwo e (lpow X m)
    rw [← lastTwo_comp, he]
  comm m x := by
    change lastTwo e (lpow X m) ≫ (x ▷ X) ▷ X = (x ▷ X) ▷ X ≫ lastTwo e (lpow X m)
    exact (lastTwo_comm e x).symm
  braid m := by
    change lastTwo e (lpow X m) ▷ X ≫ lastTwo e (lpow X m ⊗ X) ≫ lastTwo e (lpow X m) ▷ X
        - τ • lastTwo e (lpow X m) ▷ X =
      lastTwo e (lpow X m ⊗ X) ≫ lastTwo e (lpow X m) ▷ X ≫ lastTwo e (lpow X m ⊗ X)
        - τ • lastTwo e (lpow X m ⊗ X)
    exact lastTwo_braid k e τ hbraid (lpow X m)
  E_mul m x y w := hE (lpow X m) x y w
  E_one m := hE1 (lpow X m)
  E_e m := hEe (lpow X m)

end Linear

end KazhdanWenzl
