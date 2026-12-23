import Canon.Lemmas.NormalSurfaces.Conjugacy.WallShift
import Canon.Published.GroupTheory.WallSpace

/-!
# Walls between two points in two versions

The walls of a space can be given by functions to `Bool`, which say for each wall and each point on
which side the point lies, and kinds of walls by a function that gives the sort of each wall. Then
`NormalSurfaces.Conjugacy.WallSpace.sepIn` is the set of the walls of one sort between two points.
In a space with walls `Published.GroupTheory.WallSpace`, a wall is a partition of the space into two
parts, and a sort is a set of walls.

## Main definitions

* `Published.Links.SeparatingWalls.ofSide`: the space with walls of functions to `Bool`.

## Main results

* `Published.Links.SeparatingWalls.sepIn_eq`: the walls of one sort between two points agree.
* `Published.Links.SeparatingWalls.exists_side`: every space with walls is given by functions.
* `Published.Links.SeparatingWalls.finite_sepIn_iff`: the functions for which the walls of one sort
  form a space with walls.
-/

open NormalSurfaces.Conjugacy.WallSpace Published.GroupTheory

universe u v w

namespace Published.Links.SeparatingWalls

variable {V : Type u} {W : Type v} {ι : Type w} (side : W → V → Bool) (sort : W → ι) (i : ι)

/-- The space with walls whose walls have the sides given by functions to `Bool`. -/
def ofSide (hs : ∀ U, Function.Surjective (side U))
    (hf : ∀ x y, {U | side U x ≠ side U y}.Finite) : WallSpace.{u, v} V where
  Wall := W
  sides U := Setoid.ker (side U)
  card_sides U := by
    rw [Nat.card_congr (Setoid.quotientKerEquivOfSurjective _ (hs U)), Nat.card_eq_fintype_card,
      Fintype.card_bool]
  finite_separating := hf

/-- **Walls between two points.** If every wall has points on both sides and finitely many walls
separate two points, then the walls of one sort between two points, in the sense of
`NormalSurfaces.Conjugacy.WallSpace.sepIn`, are the walls of this sort among those which separate
the points in the sense of `Published.GroupTheory.WallSpace.separating`. -/
theorem sepIn_eq (hs : ∀ U, Function.Surjective (side U))
    (hf : ∀ x y, {U | side U x ≠ side U y}.Finite) (x y : V) :
    sepIn side sort i x y = {U | sort U = i} ∩ (ofSide side hs hf).separating x y :=
  rfl

/-- Every space with walls is given by functions to `Bool`. The walls in a set `S` which separate
two points in the sense of `Published.GroupTheory.WallSpace.separating` are then those between the
points in the sense of `NormalSurfaces.Conjugacy.WallSpace.sepIn`, where the sort of a wall is the
proposition that it belongs to `S`. -/
theorem exists_side (E : WallSpace.{u, v} V) :
    ∃ side : E.Wall → V → Bool, (∀ U, E.sides U = Setoid.ker (side U)) ∧
      ∀ (S : Set E.Wall) (x y : V), S ∩ E.separating x y = sepIn side (· ∈ S) True x y := by
  have e (U : E.Wall) : Nonempty (Quotient (E.sides U) ≃ Bool) :=
    ⟨(Nat.equivFinOfCardPos (by simp [E.card_sides U])).trans
      ((finCongr (E.card_sides U)).trans finTwoEquiv)⟩
  have h (U : E.Wall) (x y : V) :
      (e U).some (Quotient.mk _ x) = (e U).some (Quotient.mk _ y) ↔ E.sides U x y :=
    (e U).some.injective.eq_iff.trans Quotient.eq
  refine ⟨fun U x => (e U).some (Quotient.mk _ x), fun U => Setoid.ext fun x y => (h U x y).symm,
    fun S x y => Set.ext fun U => ?_⟩
  simp [WallSpace.separating, sepIn, h]

/-- The walls of one sort with points on both sides form a space with walls exactly when finitely
many of them are between any two points. Then those between two points in the sense of
`NormalSurfaces.Conjugacy.WallSpace.sepIn` are all the walls of this space which separate the
points in the sense of `Published.GroupTheory.WallSpace.separating`. -/
theorem finite_sepIn_iff : (∀ x y, (sepIn side sort i x y).Finite) ↔
    ∃ (E : WallSpace.{u, v} V) (f : E.Wall ↪ W), (∀ U, E.sides U = Setoid.ker (side (f U))) ∧
      ∀ x y, sepIn side sort i x y = f '' E.separating x y := by
  constructor
  · intro h
    let P (U : W) : Prop := sort U = i ∧ Function.Surjective (side U)
    refine ⟨ofSide (fun U : {U // P U} => side U) (fun U => U.2.2) fun x y =>
      ((h x y).preimage Subtype.val_injective.injOn).subset fun U hU => ⟨U.2.1, hU⟩,
      .subtype P, fun U => rfl, fun x y => Set.ext fun U => ⟨fun hU => ?_, ?_⟩⟩
    · refine ⟨⟨U, hU.1, fun b => ?_⟩, hU.2, rfl⟩
      by_cases hb : side U x = b
      · exact ⟨x, hb⟩
      · exact ⟨y, by have := hU.2; revert hb this; cases side U x <;> cases side U y <;> simp⟩
    · rintro ⟨U, hU, rfl⟩
      exact ⟨U.2.1, hU⟩
  · rintro ⟨E, f, -, h⟩ x y
    rw [h]
    exact (E.finite_separating x y).image f

end Published.Links.SeparatingWalls
