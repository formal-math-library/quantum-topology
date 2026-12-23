/-
Surfaces whose components meet both ends.
-/
import Canon.Lemmas.ClarkMorrisonWalker.EulerBound

/-!
# Tight surfaces

A surface connects its ends if every component meets both of them.  Its Euler characteristic is
then at most minus the difference of the numbers of circles of the ends; it is tight if it has no
dots and this value is reached, so that its components are spheres with holes, each with one circle
at the end with fewer circles.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.Connects.comp`: glued surfaces.
* `ClarkMorrisonWalker.DisorientedSurface.Connects.eulerChar_le`: the bound.
* `ClarkMorrisonWalker.DisorientedSurface.Connects.natCard_eq`: Euler characteristic zero.
-/

namespace ClarkMorrisonWalker.DisorientedSurface

open Sum

variable {S T U : DisorientedSmoothing}

/-- Every component of the surface meets both ends. -/
structure Connects (Y : DisorientedSurface S T) : Prop where
  /-- Every component meets the lower end. -/
  lower : Function.Surjective Y.lowerComp
  /-- Every component meets the upper end. -/
  upper : Function.Surjective Y.upperComp

/-- The surface has no dots, connects its ends and has the greatest Euler characteristic that such
a surface can have. -/
structure IsTight (Y : DisorientedSurface S T) : Prop extends Y.Connects where
  /-- There are no dots. -/
  dots : ∀ r, Y.dots r = 0
  /-- The Euler characteristic is minus the difference of the numbers of circles. -/
  euler : Y.eulerChar = -|(Nat.card S.EndCycle : ℤ) - Nat.card T.EndCycle|

/-- Surfaces that connect their ends glue to one that does. -/
theorem Connects.comp {f : DisorientedSurface S T} {g : DisorientedSurface T U} (hf : f.Connects)
    (hg : g.Connects) : (f.comp g).Connects := by
  let e := (f.componentComp g).symm
  have low : ∀ c, (f.comp g).lowerComp c = e (Quot.mk _ (inl (f.lowerComp c))) :=
    Quot.ind fun p => by rcases p with p | p <;> rfl
  have up : ∀ c, (f.comp g).upperComp c = e (Quot.mk _ (inr (g.upperComp c))) :=
    Quot.ind fun p => by rcases p with p | p <;> rfl
  have glue : ∀ c, (Quot.mk (f.ComponentJoined g) (inl (f.upperComp c))) =
      Quot.mk _ (inr (g.lowerComp c)) := fun c => Quot.sound ⟨c, rfl, rfl⟩
  constructor <;> intro k <;> obtain ⟨k, rfl⟩ := e.surjective k <;>
    induction k using Quot.ind with | mk k => ?_
  · rcases k with k | k
    · obtain ⟨c, rfl⟩ := hf.lower k
      exact ⟨c, low c⟩
    · obtain ⟨c, rfl⟩ := hg.lower k
      obtain ⟨c', h⟩ := hf.lower (f.upperComp c)
      exact ⟨c', by rw [low, h, glue]⟩
  · rcases k with k | k
    · obtain ⟨c, rfl⟩ := hf.upper k
      obtain ⟨c', h⟩ := hg.upper (g.lowerComp c)
      exact ⟨c', by rw [up, h, glue]⟩
    · obtain ⟨c, rfl⟩ := hg.upper k
      exact ⟨c, up c⟩

variable {Y : DisorientedSurface S T}

/-- **The Euler characteristic is at most minus the difference of the numbers of circles.** -/
theorem Connects.eulerChar_le (h : Y.Connects) :
    Y.eulerChar ≤ -|(Nat.card S.EndCycle : ℤ) - Nat.card T.EndCycle| := by
  have h₁ := Nat.card_le_card_of_surjective _ h.lower
  have h₂ := Nat.card_le_card_of_surjective _ h.upper
  have := Y.eulerChar_add_le
  rcases abs_cases ((Nat.card S.EndCycle : ℤ) - Nat.card T.EndCycle) with ⟨e, -⟩ | ⟨e, -⟩ <;>
    rw [e] <;> omega

/-- Of Euler characteristic zero, it has equally many circles at both ends. -/
theorem Connects.natCard_eq (h : Y.Connects) (hχ : Y.eulerChar = 0) :
    Nat.card S.EndCycle = Nat.card T.EndCycle := by
  have h₁ := h.eulerChar_le
  have h₂ := abs_nonneg ((Nat.card S.EndCycle : ℤ) - Nat.card T.EndCycle)
  have h₃ := abs_eq_zero.1 (le_antisymm (by omega) h₂)
  omega

/-- Surfaces without dots glue to one without dots. -/
theorem dots_comp {f : DisorientedSurface S T} {g : DisorientedSurface T U}
    (hf : ∀ r, f.dots r = 0) (hg : ∀ r, g.dots r = 0) (r : (f.comp g).Region) :
    (f.comp g).dots r = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun x => by rcases x with x | x <;> simp [hf, hg]

/-- A tight surface glued from above to one of Euler characteristic zero is tight. -/
theorem IsTight.comp {f : DisorientedSurface S T} {g : DisorientedSurface T U} (hf : f.IsTight)
    (hg : g.Connects) (hχ : g.eulerChar = 0) (hd : ∀ r, g.dots r = 0) : (f.comp g).IsTight where
  toConnects := hf.toConnects.comp hg
  dots := dots_comp hf.dots hd
  euler := by rw [eulerChar_comp, hχ, add_zero, hf.euler, hg.natCard_eq hχ]

/-- A tight surface glued from below to one of Euler characteristic zero is tight. -/
theorem IsTight.comp_left {f : DisorientedSurface S T} {g : DisorientedSurface T U}
    (hg : g.IsTight) (hf : f.Connects) (hχ : f.eulerChar = 0) (hd : ∀ r, f.dots r = 0) :
    (f.comp g).IsTight where
  toConnects := hf.comp hg.toConnects
  dots := dots_comp hd hg.dots
  euler := by rw [eulerChar_comp, hχ, zero_add, hg.euler, hf.natCard_eq hχ]

end ClarkMorrisonWalker.DisorientedSurface
