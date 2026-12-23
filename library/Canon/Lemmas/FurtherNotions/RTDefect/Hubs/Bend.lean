/-
Objects that are moved from one row to the other.
-/
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.States

/-!
# Bending a row

The first object before a morphism can be moved behind it, where it becomes its dual.  If a strand
from the left is joined to one of the objects, it is joined to the same object afterwards, and it
passes the moved one on the same side.

## Main definitions

* `FurtherNotions.RTDefect.bend`: the first object is moved.
* `FurtherNotions.RTDefect.bendStrand`: it is moved past a strand.

## Main results

* `FurtherNotions.RTDefect.bendStrand_comp_right`, `FurtherNotions.RTDefect.bendStrand_passOne`: strands at
  the other objects.
* `FurtherNotions.RTDefect.bendStrand_actFirst`: strands at the moved object.
* `FurtherNotions.RTDefect.bendStrand_join`, `FurtherNotions.RTDefect.bendStrand_join_passOne`,
  `FurtherNotions.RTDefect.bendStrand_join_actFirst`: the same for one of two strands.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe v u w

namespace FurtherNotions.RTDefect

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]
  {X Y Z Z' L M : B} [ExactPairing Y X]

/-- The inverse of a crossing. -/
def crossingInv (behind : Bool) (Z X : B) : X ⊗ Z ⟶ Z ⊗ X :=
  if behind then (β_ X Z).hom else (β_ Z X).inv

theorem strandCrossing_crossingInv (b : Bool) : strandCrossing b Z X ≫ crossingInv b Z X = 𝟙 _ := by
  cases b <;> simp [strandCrossing, crossingInv]

theorem crossingInv_strandCrossing (b : Bool) : crossingInv b Z X ≫ strandCrossing b Z X = 𝟙 _ := by
  cases b <;> simp [strandCrossing, crossingInv]

theorem crossingInv_naturality_left (b : Bool) (t : Z' ⟶ Z) (X : B) :
    X ◁ t ≫ crossingInv b Z X = crossingInv b Z' X ≫ t ▷ X := by
  cases b
  · exact BraidedCategory.braiding_inv_naturality_right X t
  · exact BraidedCategory.braiding_naturality_right X t

theorem crossingInv_naturality_right (b : Bool) (Z : B) {X X' : B} (f : X ⟶ X') :
    f ▷ Z ≫ crossingInv b Z X' = crossingInv b Z X ≫ Z ◁ f := by
  cases b
  · exact BraidedCategory.braiding_inv_naturality_left f Z
  · exact BraidedCategory.braiding_naturality_left f Z

theorem crossingInv_tensor_left (b : Bool) (Z Z' X : B) :
    crossingInv b (Z ⊗ Z') X = (α_ X Z Z').inv ≫ crossingInv b Z X ▷ Z' ≫ (α_ Z X Z').hom ≫
      Z ◁ crossingInv b Z' X ≫ (α_ Z Z' X).inv := by
  cases b
  · exact BraidedCategory.braiding_tensor_left_inv Z Z' X
  · exact BraidedCategory.braiding_tensor_right_hom X Z Z'

theorem crossingInv_tensor_right (b : Bool) (Z X X' : B) :
    crossingInv b Z (X ⊗ X') = (α_ X X' Z).hom ≫ X ◁ crossingInv b Z X' ≫ (α_ X Z X').inv ≫
      crossingInv b Z X ▷ X' ≫ (α_ Z X X').hom := by
  cases b
  · exact BraidedCategory.braiding_tensor_right_inv Z X X'
  · exact BraidedCategory.braiding_tensor_left_hom X X' Z

/-- The first object before a morphism is moved behind it. -/
abbrev bend (Y : B) [ExactPairing Y X] (f : X ⊗ L ⟶ M) : L ⟶ Y ⊗ M :=
  tensorLeftHomEquiv L Y X M f

/-- The same for morphisms with a strand from the left. -/
def bendStrand (Y : B) [ExactPairing Y X] (b : Bool) (g : Z ⊗ X ⊗ L ⟶ M) : Z ⊗ L ⟶ Y ⊗ M :=
  bend Y ((α_ X Z L).inv ≫ crossingInv b Z X ▷ L ≫ (α_ Z X L).hom ≫ g)

theorem bendStrand_injective (b : Bool) :
    Function.Injective (bendStrand Y b : (Z ⊗ X ⊗ L ⟶ M) → _) := fun g g' h => by
  have h := (tensorLeftHomEquiv (Z ⊗ L) Y X M).injective h
  have := congrArg ((α_ Z X L).inv ≫ strandCrossing b Z X ▷ L ≫ (α_ X Z L).hom ≫ ·) h
  simpa [← comp_whiskerRight_assoc, strandCrossing_crossingInv] using this

/-- A strand that crosses one end of a coevaluation may come from the other side. -/
theorem coevaluation_crossing (b : Bool) (Z : B) :
    (λ_ Z).inv ≫ η_ Y X ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ crossingInv b Z X =
      (ρ_ Z).inv ≫ Z ◁ η_ Y X ≫ (α_ Z Y X).inv ≫ strandCrossing b Z Y ▷ X ≫ (α_ Y Z X).hom := by
  have hu : strandCrossing b Z (𝟙_ B) = (ρ_ Z).hom ≫ (λ_ Z).inv := by
    cases b
    · exact braiding_tensorUnit_right Z
    · exact braiding_inv_tensorUnit_left Z
  have h := strandCrossing_naturality_right b Z (η_ Y X)
  rw [hu, strandCrossing_tensor_right] at h
  have h' := congrArg ((ρ_ Z).inv ≫ · ≫ (α_ Y X Z).hom ≫ Y ◁ crossingInv b Z X) h
  simp only [Category.assoc, Iso.inv_hom_id_assoc] at h'
  rw [← h', ← MonoidalCategory.whiskerLeft_comp, strandCrossing_crossingInv]
  simp

/-- A strand of the unit can be left out. -/
theorem bendStrand_unit (b : Bool) (f : X ⊗ L ⟶ M) :
    bendStrand Y b ((λ_ (X ⊗ L)).hom ≫ f) = (λ_ L).hom ≫ bend Y f := by
  have h : crossingInv b (𝟙_ B) X = (ρ_ X).hom ≫ (λ_ X).inv := by
    cases b
    · exact braiding_inv_tensorUnit_left X
    · exact braiding_tensorUnit_right X
  simp only [bendStrand, bend, tensorLeftHomEquiv, Equiv.coe_fn_mk, h]
  monoidal

/-- A morphism before the strand, such as a turn. -/
theorem bendStrand_comp (b : Bool) (t : Z' ⟶ Z) (g : Z ⊗ X ⊗ L ⟶ M) :
    bendStrand Y b (t ▷ _ ≫ g) = t ▷ L ≫ bendStrand Y b g := by
  calc _ = 𝟙 _ ⊗≫ η_ Y X ▷ (Z' ⊗ L) ⊗≫ Y ◁ (crossingInv b Z' X ≫ t ▷ X) ▷ L ⊗≫ Y ◁ g := by
        simp only [bendStrand, bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ Y X ▷ Z' ≫ (Y ⊗ X) ◁ t) ▷ L ⊗≫ Y ◁ crossingInv b Z X ▷ L ⊗≫ Y ◁ g := by
        rw [← crossingInv_naturality_left]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [bendStrand, bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]; monoidal

/-- A strand that is joined after the morphism. -/
theorem bendStrand_comp_right (b : Bool) (f : X ⊗ L ⟶ M) (c : Z ⊗ M ⟶ M) :
    bendStrand Y b (Z ◁ f ≫ c) = Z ◁ bend Y f ≫ passOne b Y c := by
  have h := coevaluation_crossing (Y := Y) (X := X) b Z
  calc _ = 𝟙 _ ⊗≫ ((λ_ Z).inv ≫ η_ Y X ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ crossingInv b Z X) ▷ L ⊗≫
        Y ◁ (Z ◁ f ≫ c) := by
        simp only [bendStrand, bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]; monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ η_ Y X ▷ L ⊗≫ (strandCrossing b Z Y ▷ (X ⊗ L) ≫ (Y ⊗ Z) ◁ f) ⊗≫ Y ◁ c := by
        rw [h]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [bend, tensorLeftHomEquiv, Equiv.coe_fn_mk, passOne]; monoidal

/-- A strand that is joined to another object before the morphism. -/
theorem bendStrand_passOne (b : Bool) (f : X ⊗ L ⟶ M) (c : Z ⊗ L ⟶ L) :
    bendStrand Y b (passOne b X c ≫ f) = c ≫ bend Y f := by
  calc _ = 𝟙 _ ⊗≫ η_ Y X ▷ (Z ⊗ L) ⊗≫ Y ◁ (crossingInv b Z X ≫ strandCrossing b Z X) ▷ L ⊗≫
        Y ◁ X ◁ c ⊗≫ Y ◁ f := by
        simp only [bendStrand, bend, tensorLeftHomEquiv, Equiv.coe_fn_mk, passOne]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ Y X ▷ (Z ⊗ L) ≫ (Y ⊗ X) ◁ c) ⊗≫ Y ◁ f := by
        rw [crossingInv_strandCrossing]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]; monoidal

/-- A strand that is joined to the first object. -/
theorem bendStrand_actFirst (b : Bool) (f : X ⊗ L ⟶ M) {t : Z ⟶ Z} {a : Z ⊗ X ⟶ X}
    {a' : Z ⊗ Y ⟶ Y} (h : Z ◁ η_ Y X ≫ actFirst X a' = t ▷ 𝟙_ B ≫ Z ◁ η_ Y X ≫ passOne b Y a) :
    bendStrand Y b (t ▷ _ ≫ actFirst L a ≫ f) = Z ◁ bend Y f ≫ actFirst M a' := by
  have h' := coevaluation_crossing (Y := Y) (X := X) b Z
  rw [bendStrand_comp]
  calc _ = 𝟙 _ ⊗≫ t ▷ L ⊗≫ ((λ_ Z).inv ≫ η_ Y X ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ crossingInv b Z X) ▷ L ⊗≫
        Y ◁ a ▷ L ⊗≫ Y ◁ f := by
        simp only [bendStrand, bend, tensorLeftHomEquiv, Equiv.coe_fn_mk, actFirst]; monoidal
    _ = 𝟙 _ ⊗≫ (t ▷ 𝟙_ B ≫ Z ◁ η_ Y X ≫ passOne b Y a) ▷ L ⊗≫ Y ◁ f := by
        rw [h']; simp only [passOne]; monoidal
    _ = 𝟙 _ ⊗≫ Z ◁ η_ Y X ▷ L ⊗≫ (a' ▷ (X ⊗ L) ≫ Y ◁ f) := by
        rw [← h]; simp only [actFirst]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [bend, tensorLeftHomEquiv, Equiv.coe_fn_mk, actFirst]; monoidal

/-- Of two strands the second one is joined after the morphism. -/
theorem bendStrand_join (b : Bool) (g : Z ⊗ X ⊗ L ⟶ M) (c : Z' ⊗ M ⟶ M) :
    bendStrand Y b ((α_ Z' Z (X ⊗ L)).hom ≫ Z' ◁ g ≫ c) =
      (α_ Z' Z L).hom ≫ Z' ◁ bendStrand Y b g ≫ passOne b Y c := by
  calc _ = 𝟙 _ ⊗≫ ((λ_ Z').inv ≫ η_ Y X ▷ Z' ≫ (α_ Y X Z').hom ≫
        Y ◁ crossingInv b Z' X) ▷ (Z ⊗ L) ⊗≫ Y ◁ Z' ◁ crossingInv b Z X ▷ L ⊗≫
          Y ◁ (Z' ◁ g ≫ c) := by
        simp only [bendStrand, bend, tensorLeftHomEquiv, Equiv.coe_fn_mk, crossingInv_tensor_left]
        monoidal
    _ = 𝟙 _ ⊗≫ Z' ◁ η_ Y X ▷ (Z ⊗ L) ⊗≫ (strandCrossing b Z' Y ▷ (X ⊗ Z ⊗ L) ≫
        (Y ⊗ Z') ◁ (𝟙 _ ⊗≫ crossingInv b Z X ▷ L ⊗≫ g)) ⊗≫ Y ◁ c := by
        rw [coevaluation_crossing]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [bendStrand, bend, tensorLeftHomEquiv, Equiv.coe_fn_mk, passOne]; monoidal

/-- Of two strands the first one is joined to another object before the morphism. -/
theorem bendStrand_join_passOne (b : Bool) (g : Z' ⊗ X ⊗ L ⟶ M) (c : Z ⊗ L ⟶ L) :
    bendStrand Y b ((α_ Z' Z (X ⊗ L)).hom ≫ Z' ◁ passOne b X c ≫ g) =
      (α_ Z' Z L).hom ≫ Z' ◁ c ≫ bendStrand Y b g := by
  calc _ = 𝟙 _ ⊗≫ η_ Y X ▷ (Z' ⊗ Z ⊗ L) ⊗≫ Y ◁ crossingInv b Z' X ▷ (Z ⊗ L) ⊗≫
        Y ◁ Z' ◁ (crossingInv b Z X ≫ strandCrossing b Z X) ▷ L ⊗≫ Y ◁ Z' ◁ X ◁ c ⊗≫ Y ◁ g := by
        simp only [bendStrand, bend, tensorLeftHomEquiv, Equiv.coe_fn_mk, passOne,
          crossingInv_tensor_left]
        monoidal
    _ = 𝟙 _ ⊗≫ η_ Y X ▷ (Z' ⊗ Z ⊗ L) ⊗≫ Y ◁ (crossingInv b Z' X ▷ (Z ⊗ L) ≫ (Z' ⊗ X) ◁ c) ⊗≫
        Y ◁ g := by
        rw [crossingInv_strandCrossing]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ Y X ▷ (Z' ⊗ Z ⊗ L) ≫ (Y ⊗ X) ◁ Z' ◁ c) ⊗≫ Y ◁ crossingInv b Z' X ▷ L ⊗≫
        Y ◁ g := by
        rw [← whisker_exchange]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [bendStrand, bend, tensorLeftHomEquiv, Equiv.coe_fn_mk]; monoidal

/-- Of two strands the first one is joined to the first object.  When this object is moved, the
strand is joined after the other one. -/
theorem bendStrand_join_actFirst (b : Bool) (g : Z' ⊗ X ⊗ L ⟶ M) {a : Z ⊗ X ⟶ X} {a' : Z ⊗ Y ⟶ Y}
    (h : Z ◁ η_ Y X ≫ actFirst X a' = Z ◁ η_ Y X ≫ passOne b Y a) :
    bendStrand Y b ((α_ Z' Z (X ⊗ L)).hom ≫ Z' ◁ actFirst L a ≫ g) =
      strandCrossing b Z' Z ▷ L ≫ (α_ Z Z' L).hom ≫ Z ◁ bendStrand Y b g ≫ actFirst M a' := by
  have h₁ := crossingInv_naturality_left b (strandCrossing b Z' Z) X
  have h₂ := crossingInv_naturality_right b Z' a
  rw [crossingInv_tensor_left, crossingInv_tensor_left] at h₁
  rw [crossingInv_tensor_right] at h₂
  symm
  calc _ = 𝟙 _ ⊗≫ strandCrossing b Z' Z ▷ L ⊗≫ Z ◁ η_ Y X ▷ (Z' ⊗ L) ⊗≫
        ((Z ⊗ Y) ◁ (𝟙 (X ⊗ Z' ⊗ L) ⊗≫ crossingInv b Z' X ▷ L ⊗≫ g) ≫ a' ▷ M) := by
        simp only [bendStrand, bend, tensorLeftHomEquiv, Equiv.coe_fn_mk, actFirst]; monoidal
    _ = 𝟙 _ ⊗≫ strandCrossing b Z' Z ▷ L ⊗≫ (Z ◁ η_ Y X ≫ actFirst X a') ▷ (Z' ⊗ L) ⊗≫
        Y ◁ crossingInv b Z' X ▷ L ⊗≫ Y ◁ g := by
        rw [whisker_exchange]; simp only [actFirst]; monoidal
    _ = 𝟙 _ ⊗≫ strandCrossing b Z' Z ▷ L ⊗≫ ((ρ_ Z).inv ≫ Z ◁ η_ Y X ≫ (α_ Z Y X).inv ≫
        strandCrossing b Z Y ▷ X ≫ (α_ Y Z X).hom) ▷ (Z' ⊗ L) ⊗≫
          Y ◁ (a ▷ Z' ≫ crossingInv b Z' X) ▷ L ⊗≫ Y ◁ g := by
        rw [h]; simp only [passOne]; monoidal
    _ = 𝟙 _ ⊗≫ (𝟙_ B ◁ strandCrossing b Z' Z ≫ η_ Y X ▷ (Z ⊗ Z')) ▷ L ⊗≫
        Y ◁ (𝟙 (X ⊗ Z ⊗ Z') ⊗≫ crossingInv b Z X ▷ Z' ⊗≫ Z ◁ crossingInv b Z' X ⊗≫
          crossingInv b Z' Z ▷ X) ▷ L ⊗≫ Y ◁ Z' ◁ a ▷ L ⊗≫ Y ◁ g := by
        rw [← coevaluation_crossing, h₂]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Y X ▷ (Z' ⊗ Z ⊗ L) ⊗≫
        Y ◁ (X ◁ strandCrossing b Z' Z ≫ (α_ X Z Z').inv ≫ crossingInv b Z X ▷ Z' ≫
          (α_ Z X Z').hom ≫ Z ◁ crossingInv b Z' X ≫ (α_ Z Z' X).inv) ▷ L ⊗≫
            Y ◁ crossingInv b Z' Z ▷ (X ⊗ L) ⊗≫ Y ◁ Z' ◁ a ▷ L ⊗≫ Y ◁ g := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ Y X ▷ (Z' ⊗ Z ⊗ L) ⊗≫ Y ◁ (crossingInv b Z' X ▷ Z ⊗≫
        Z' ◁ crossingInv b Z X) ▷ L ⊗≫ Y ◁ (strandCrossing b Z' Z ≫ crossingInv b Z' Z) ▷ (X ⊗ L) ⊗≫
          Y ◁ Z' ◁ a ▷ L ⊗≫ Y ◁ g := by
        rw [h₁]; monoidal
    _ = _ := by
        rw [strandCrossing_crossingInv]
        simp only [bendStrand, bend, tensorLeftHomEquiv, Equiv.coe_fn_mk, actFirst,
          crossingInv_tensor_left]
        monoidal

end FurtherNotions.RTDefect

end
