/-
The annulus that caps a circle is a surface.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Cap

/-!
# The capping annulus

## Main results

* `FurtherNotions.CircleCap.isNodal_capCell`: the annulus from a circle to an interval is a surface.
-/

universe u

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem ChainFactorization.CellList

variable {L : Type u}

/-- The annulus from a circle to an interval is a surface. -/
theorem isNodal_capCell (b : L) : (capCell b).IsNodal :=
  ⟨by simp [slots, capCell, word],
  show [1, 4, 2, 5, 3, 0].Perm [0, 1, 2, 3, 4, 5] by decide,
  .refl _,
  .refl _,
  .refl _,
  .refl _,
  by simp [capCell],
  by simp [capCell],
  fun x y h => by
    have : x = 1 ∧ y = 4 ∨ x = 2 ∧ y = 5 := by simpa [capCell] using h
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := this <;> exact ⟨rfl, rfl⟩,
  by simp [capCell],
  fun o x h => by
    obtain ⟨rfl, rfl⟩ : o = 0 ∧ x = 0 := by simpa [capCell] using h
    exact ⟨rfl, rfl⟩,
  fun c x h => by
    obtain ⟨rfl, rfl⟩ : c = 0 ∧ x = 3 := by simpa [capCell] using h
    exact ⟨rfl, rfl⟩,
  fun x hx h => by
    have hs : (capCell b).faceStep = (capCell ()).faceStep := rfl
    have h₁ : (capCell ()).faceStep 1 = 5 := by decide
    have h₅ : (capCell ()).faceStep 5 = 3 := by decide
    refine ⟨3, by simp [closedInSlots, capCell, closedInIndex], ?_⟩
    rw [hs]
    simp [slots, capCell, word] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd h (Option.some_ne_none b)
    · exact ⟨2, by rw [zpow_two, Equiv.Perm.mul_apply, h₁, h₅]⟩
    · exact absurd h (Option.some_ne_none b)
    · exact .refl _ _
    · exact absurd h (Option.some_ne_none b)
    · exact ⟨1, by rw [zpow_one, h₅]⟩,
  fun x hx y hy _ => by
    simp [closedInSlots, capCell, closedInIndex] at hx hy
    omega⟩

end FurtherNotions.CircleCap
