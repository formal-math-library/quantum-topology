/-
The monad of conjugation coends for a comonoidal structure on the identity functor.
-/
import Canon.Lemmas.CategoryTheory.CentralMonad.Monad

/-!
# The central monad of a comonoidal structure on the identity functor

Let `t X Y : X ⊗ Y ⟶ X ⊗ Y` and `c : 𝟙 ⟶ 𝟙` make the identity functor of a monoidal category
comonoidal. For a choice `K V` of conjugation coends, `V ↦ (K V).T` is then a monad, with unit
`(c ⊗ T V) u_𝟙` and a multiplication `m` such that the two-step universal family followed by `m`
is `(t X Y ⊗ T V) u_{X ⊗ Y}`. This is the monad `Z_T` of Bruguières and Virelizier for `T` the
identity functor with that comonoidal structure; the central Hopf monad is the case in which `t`
and `c` are identities.

* `FurtherTheory.CentralHopfMonad.Twist`: the data `t`, `c` with their laws.
* `FurtherTheory.CentralHopfMonad.Twist.mul`, `FurtherTheory.CentralHopfMonad.Twist.unit`: the
  maps, with the laws `mul_naturality`, `mul_assoc`, `unit_naturality`, `unit_mul`,
  `map_unit_mul`.
-/

open CategoryTheory MonoidalCategory CentralMonad

universe v u

namespace FurtherTheory.CentralHopfMonad

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- A comonoidal structure on the identity functor. -/
structure Twist where
  /-- The comultiplication. -/
  t : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y
  /-- The counit. -/
  c : 𝟙_ C ⟶ 𝟙_ C
  natural_left : ∀ {X X' : C} (f : X ⟶ X') (Y : C), f ▷ Y ≫ t X' Y = t X Y ≫ f ▷ Y
  natural_right : ∀ (X : C) {Y Y' : C} (f : Y ⟶ Y'), X ◁ f ≫ t X Y' = t X Y ≫ X ◁ f
  coassoc : ∀ X Y Z : C, t (X ⊗ Y) Z ≫ t X Y ▷ Z =
    (α_ X Y Z).hom ≫ t X (Y ⊗ Z) ≫ X ◁ t Y Z ≫ (α_ X Y Z).inv
  counit_left : ∀ X : C, t (𝟙_ C) X ≫ c ▷ X = 𝟙 _
  counit_right : ∀ X : C, t X (𝟙_ C) ≫ X ◁ c = 𝟙 _

namespace Twist

variable {C} (θ : Twist C) (K : ∀ V : C, ConjCoend V)

/-- The twisted family at a tensor product is natural in the first factor. -/
theorem braid_natural_aux (V U : C) {Z Z' : C} (f : Z ⟶ Z') :
    (V ◁ f) ▷ U ≫ (α_ V Z' U).hom ≫ (K V).u (Z' ⊗ U) ≫ θ.t Z' U ▷ (K V).T ≫
        (α_ Z' U (K V).T).hom =
      ((α_ V Z U).hom ≫ (K V).u (Z ⊗ U) ≫ θ.t Z U ▷ (K V).T ≫ (α_ Z U (K V).T).hom) ≫
        f ▷ (U ⊗ (K V).T) := by
  rw [associator_naturality_middle_assoc, (K V).u_natural_assoc]
  simp only [← comp_whiskerRight_assoc, θ.natural_left]
  simp

/-- The twisted half-braiding of a conjugation coend. -/
noncomputable def braid (V U : C) : (K V).T ⊗ U ⟶ U ⊗ (K V).T :=
  (K V).desc (fun Z => (α_ V Z U).hom ≫ (K V).u (Z ⊗ U) ≫ θ.t Z U ▷ (K V).T ≫
    (α_ Z U (K V).T).hom) (θ.braid_natural_aux K V U)

/-- The defining property of the twisted half-braiding. -/
@[reassoc]
theorem u_braid (V Z U : C) :
    (K V).u Z ▷ U ≫ (α_ Z (K V).T U).hom ≫ Z ◁ θ.braid K V U =
      (α_ V Z U).hom ≫ (K V).u (Z ⊗ U) ≫ θ.t Z U ▷ (K V).T ≫ (α_ Z U (K V).T).hom :=
  (K V).u_desc _ (θ.braid_natural_aux K V U) Z

/-- The twisted half-braiding is natural in the object that it passes. -/
theorem braid_natural (V : C) {U U' : C} (f : U ⟶ U') :
    (K V).T ◁ f ≫ θ.braid K V U' = θ.braid K V U ≫ f ▷ (K V).T := by
  apply (K V).hom_ext
  intro Z
  calc
    _ = 𝟙 _ ⊗≫ ((K V).u Z ▷ U ≫ (Z ⊗ (K V).T) ◁ f) ⊗≫ Z ◁ θ.braid K V U' := by monoidal
    _ = 𝟙 _ ⊗≫ (V ⊗ Z) ◁ f ⊗≫
          ((K V).u Z ▷ U' ≫ (α_ Z (K V).T U').hom ≫ Z ◁ θ.braid K V U') := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (V ◁ (Z ◁ f) ≫ (K V).u (Z ⊗ U')) ⊗≫ θ.t Z U' ▷ (K V).T ⊗≫ 𝟙 _ := by
      rw [u_braid]; monoidal
    _ = 𝟙 _ ⊗≫ (K V).u (Z ⊗ U) ⊗≫ (Z ◁ f ≫ θ.t Z U') ▷ (K V).T ⊗≫ 𝟙 _ := by
      rw [(K V).u_natural]; monoidal
    _ = 𝟙 _ ⊗≫ ((α_ V Z U).hom ≫ (K V).u (Z ⊗ U) ≫ θ.t Z U ▷ (K V).T ≫
          (α_ Z U (K V).T).hom) ⊗≫ Z ◁ f ▷ (K V).T := by
      rw [θ.natural_right]; monoidal
    _ = 𝟙 _ ⊗≫ ((K V).u Z ▷ U ≫ (α_ Z (K V).T U).hom ≫ Z ◁ θ.braid K V U) ⊗≫
          Z ◁ f ▷ (K V).T := by
      rw [u_braid]
    _ = _ := by monoidal

/-- Two twisted half-braidings, one after the other, are the one at the tensor product followed by
`t`. -/
theorem braid_tensor (V U U' : C) :
    (α_ (K V).T U U').inv ≫ θ.braid K V U ▷ U' ≫ (α_ U (K V).T U').hom ≫ U ◁ θ.braid K V U' =
      θ.braid K V (U ⊗ U') ≫ θ.t U U' ▷ (K V).T ≫ (α_ U U' (K V).T).hom := by
  apply (K V).hom_ext
  intro Z
  calc
    _ = 𝟙 _ ⊗≫ ((K V).u Z ▷ U ≫ (α_ Z (K V).T U).hom ≫ Z ◁ θ.braid K V U) ▷ U' ⊗≫
          (Z ⊗ U) ◁ θ.braid K V U' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (K V).u (Z ⊗ U) ▷ U' ⊗≫
          (θ.t Z U ▷ ((K V).T ⊗ U') ≫ (Z ⊗ U) ◁ θ.braid K V U') ⊗≫ 𝟙 _ := by
      rw [u_braid]; monoidal
    _ = 𝟙 _ ⊗≫ ((K V).u (Z ⊗ U) ▷ U' ≫ (α_ (Z ⊗ U) (K V).T U').hom ≫
          (Z ⊗ U) ◁ θ.braid K V U') ⊗≫ θ.t Z U ▷ (U' ⊗ (K V).T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (K V).u ((Z ⊗ U) ⊗ U') ≫ (θ.t (Z ⊗ U) U' ≫ θ.t Z U ▷ U') ▷ (K V).T ⊗≫
          𝟙 _ := by
      rw [u_braid]; monoidal
    _ = 𝟙 _ ⊗≫ (V ◁ (α_ Z U U').inv ≫ (K V).u ((Z ⊗ U) ⊗ U') ≫ (α_ Z U U').hom ▷ (K V).T) ≫
          θ.t Z (U ⊗ U') ▷ (K V).T ⊗≫ Z ◁ θ.t U U' ▷ (K V).T ⊗≫ 𝟙 _ := by
      rw [θ.coassoc]; monoidal
    _ = 𝟙 _ ⊗≫ ((K V).u Z ▷ (U ⊗ U') ≫ (α_ Z (K V).T (U ⊗ U')).hom ≫
          Z ◁ θ.braid K V (U ⊗ U')) ⊗≫ Z ◁ θ.t U U' ▷ (K V).T ⊗≫ 𝟙 _ := by
      rw [u_braid, (K V).u_assoc]; monoidal
    _ = _ := by monoidal

/-- The action on morphisms commutes with the twisted half-braidings. -/
@[reassoc]
theorem map_braid {V V' : C} (f : V ⟶ V') (U : C) :
    map K f ▷ U ≫ θ.braid K V' U = θ.braid K V U ≫ U ◁ map K f := by
  apply (K V).hom_ext
  intro Z
  calc
    _ = 𝟙 _ ⊗≫ ((K V).u Z ≫ Z ◁ map K f) ▷ U ⊗≫ Z ◁ θ.braid K V' U := by
      monoidal
    _ = 𝟙 _ ⊗≫ f ▷ Z ▷ U ⊗≫
          ((K V').u Z ▷ U ≫ (α_ Z (K V').T U).hom ≫ Z ◁ θ.braid K V' U) := by
      rw [u_map]; monoidal
    _ = 𝟙 _ ⊗≫ (f ▷ (Z ⊗ U) ≫ (K V').u (Z ⊗ U)) ⊗≫ θ.t Z U ▷ (K V').T ⊗≫ 𝟙 _ := by
      rw [u_braid]; monoidal
    _ = 𝟙 _ ⊗≫ (K V).u (Z ⊗ U) ⊗≫ ((Z ⊗ U) ◁ map K f ≫ θ.t Z U ▷ (K V').T) ⊗≫ 𝟙 _ := by
      rw [← u_map]; monoidal
    _ = 𝟙 _ ⊗≫ ((α_ V Z U).hom ≫ (K V).u (Z ⊗ U) ≫ θ.t Z U ▷ (K V).T ≫
          (α_ Z U (K V).T).hom) ⊗≫ Z ◁ U ◁ map K f := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((K V).u Z ▷ U ≫ (α_ Z (K V).T U).hom ≫ Z ◁ θ.braid K V U) ⊗≫
          Z ◁ U ◁ map K f := by
      rw [u_braid]
    _ = _ := by
      monoidal

/-- The twisted multiplication. -/
noncomputable def mul (V : C) : (K (K V).T).T ⟶ (K V).T :=
  (K (K V).T).desc₀ (θ.braid K V) fun f => θ.braid_natural K V f

/-- The defining property of the twisted multiplication. -/
@[reassoc]
theorem u_mul (V Z : C) : (K (K V).T).u Z ≫ Z ◁ θ.mul K V = θ.braid K V Z :=
  (K (K V).T).u_desc₀ _ (fun f => θ.braid_natural K V f) Z

/-- The two-step universal family composed with the twisted multiplication. -/
theorem u_u_mul (V Z U : C) :
    (K V).u Z ▷ U ≫ (α_ Z (K V).T U).hom ≫ Z ◁ ((K (K V).T).u U ≫ U ◁ θ.mul K V) =
      (α_ V Z U).hom ≫ (K V).u (Z ⊗ U) ≫ θ.t Z U ▷ (K V).T ≫ (α_ Z U (K V).T).hom := by
  rw [u_mul, u_braid]

/-- The twisted multiplication is natural. -/
theorem mul_naturality {V V' : C} (f : V ⟶ V') :
    map K (map K f) ≫ θ.mul K V' = θ.mul K V ≫ map K f := by
  apply (K (K V).T).hom_ext₀
  intro Z
  rw [MonoidalCategory.whiskerLeft_comp, u_map_assoc, u_mul, MonoidalCategory.whiskerLeft_comp,
    u_mul_assoc, map_braid]

/-- The twisted multiplication commutes with the twisted half-braidings. -/
theorem mul_braid (V U : C) :
    θ.mul K V ▷ U ≫ θ.braid K V U = θ.braid K (K V).T U ≫ U ◁ θ.mul K V := by
  apply (K (K V).T).hom_ext
  intro Z
  calc
    _ = 𝟙 _ ⊗≫ ((K (K V).T).u Z ≫ Z ◁ θ.mul K V) ▷ U ⊗≫ Z ◁ θ.braid K V U := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((α_ (K V).T Z U).inv ≫ θ.braid K V Z ▷ U ≫ (α_ Z (K V).T U).hom ≫
          Z ◁ θ.braid K V U) := by
      rw [u_mul]; monoidal
    _ = 𝟙 _ ⊗≫ ((K (K V).T).u (Z ⊗ U) ≫ (Z ⊗ U) ◁ θ.mul K V) ≫ θ.t Z U ▷ (K V).T ⊗≫
          𝟙 _ := by
      rw [braid_tensor, u_mul]; monoidal
    _ = 𝟙 _ ⊗≫ (K (K V).T).u (Z ⊗ U) ≫ (θ.t Z U ▷ (K (K V).T).T ≫ (Z ⊗ U) ◁ θ.mul K V) ⊗≫
          𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ ((α_ (K V).T Z U).hom ≫ (K (K V).T).u (Z ⊗ U) ≫ θ.t Z U ▷ (K (K V).T).T ≫
          (α_ Z U (K (K V).T).T).hom) ⊗≫ Z ◁ U ◁ θ.mul K V := by
      monoidal
    _ = 𝟙 _ ⊗≫ ((K (K V).T).u Z ▷ U ≫ (α_ Z (K (K V).T).T U).hom ≫
          Z ◁ θ.braid K (K V).T U) ⊗≫ Z ◁ U ◁ θ.mul K V := by
      rw [u_braid]
    _ = _ := by
      monoidal

/-- The twisted multiplication is associative. -/
theorem mul_assoc (V : C) :
    map K (θ.mul K V) ≫ θ.mul K V = θ.mul K (K V).T ≫ θ.mul K V := by
  apply (K (K (K V).T).T).hom_ext₀
  intro Z
  rw [MonoidalCategory.whiskerLeft_comp, u_map_assoc, u_mul, MonoidalCategory.whiskerLeft_comp,
    u_mul_assoc, mul_braid]

/-- The twisted unit. -/
noncomputable def unit (V : C) : V ⟶ (K V).T :=
  (ρ_ V).inv ≫ (K V).u (𝟙_ C) ≫ θ.c ▷ (K V).T ≫ (λ_ (K V).T).hom

/-- The twisted unit is natural. -/
theorem unit_naturality {V V' : C} (f : V ⟶ V') :
    f ≫ θ.unit K V' = θ.unit K V ≫ map K f := by
  dsimp only [unit]
  calc
    _ = (ρ_ V).inv ≫ (f ▷ 𝟙_ C ≫ (K V').u (𝟙_ C)) ≫ θ.c ▷ (K V').T ≫ (λ_ (K V').T).hom := by
      monoidal
    _ = (ρ_ V).inv ≫ (K V).u (𝟙_ C) ≫ (𝟙_ C ◁ map K f ≫ θ.c ▷ (K V').T) ≫
          (λ_ (K V').T).hom := by
      rw [← u_map]; monoidal
    _ = _ := by
      rw [whisker_exchange]; monoidal

/-- The twisted half-braiding at the unit object, followed by `c`. -/
theorem braid_unit (V : C) :
    θ.braid K V (𝟙_ C) ≫ θ.c ▷ (K V).T = (ρ_ (K V).T).hom ≫ (λ_ (K V).T).inv := by
  apply (K V).hom_ext
  intro Z
  calc
    _ = 𝟙 _ ⊗≫ ((K V).u Z ▷ 𝟙_ C ≫ (α_ Z (K V).T (𝟙_ C)).hom ≫ Z ◁ θ.braid K V (𝟙_ C)) ⊗≫
          Z ◁ θ.c ▷ (K V).T := by monoidal
    _ = 𝟙 _ ⊗≫ (K V).u (Z ⊗ 𝟙_ C) ≫ (θ.t Z (𝟙_ C) ≫ Z ◁ θ.c) ▷ (K V).T ⊗≫ 𝟙 _ := by
      rw [u_braid]; monoidal
    _ = _ := by
      rw [θ.counit_right, (K V).u_unit]; monoidal

/-- The twisted unit is a left unit. -/
theorem unit_mul (V : C) : θ.unit K (K V).T ≫ θ.mul K V = 𝟙 _ := by
  dsimp only [unit]
  calc
    _ = (ρ_ (K V).T).inv ≫ (K (K V).T).u (𝟙_ C) ≫
          (θ.c ▷ (K (K V).T).T ≫ 𝟙_ C ◁ θ.mul K V) ≫ (λ_ (K V).T).hom := by
      monoidal
    _ = (ρ_ (K V).T).inv ≫ ((K (K V).T).u (𝟙_ C) ≫ 𝟙_ C ◁ θ.mul K V) ≫ θ.c ▷ (K V).T ≫
          (λ_ (K V).T).hom := by
      rw [← whisker_exchange]; monoidal
    _ = (ρ_ (K V).T).inv ≫ (θ.braid K V (𝟙_ C) ≫ θ.c ▷ (K V).T) ≫ (λ_ (K V).T).hom := by
      rw [u_mul]; monoidal
    _ = _ := by
      rw [braid_unit]; monoidal

/-- The twisted unit is a right unit. -/
theorem map_unit_mul (V : C) : map K (θ.unit K V) ≫ θ.mul K V = 𝟙 _ := by
  apply (K V).hom_ext₀
  intro Z
  have n : (K V).u (𝟙_ C ⊗ Z) = V ◁ (λ_ Z).hom ≫ (K V).u Z ≫ (λ_ Z).inv ▷ (K V).T := by
    rw [(K V).u_natural_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight,
      Category.comp_id]
  rw [MonoidalCategory.whiskerLeft_comp, u_map_assoc, u_mul]
  dsimp only [unit]
  calc
    _ = 𝟙 _ ⊗≫ (K V).u (𝟙_ C) ▷ Z ⊗≫ (θ.c ▷ ((K V).T ⊗ Z) ≫ 𝟙_ C ◁ θ.braid K V Z) ⊗≫
          𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ ((K V).u (𝟙_ C) ▷ Z ≫ (α_ (𝟙_ C) (K V).T Z).hom ≫ 𝟙_ C ◁ θ.braid K V Z) ⊗≫
          θ.c ▷ (Z ⊗ (K V).T) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (K V).u (𝟙_ C ⊗ Z) ≫ (θ.t (𝟙_ C) Z ≫ θ.c ▷ Z) ▷ (K V).T ⊗≫ 𝟙 _ := by
      rw [u_braid]; monoidal
    _ = _ := by
      rw [θ.counit_left, n]; monoidal

end Twist

end FurtherTheory.CentralHopfMonad
