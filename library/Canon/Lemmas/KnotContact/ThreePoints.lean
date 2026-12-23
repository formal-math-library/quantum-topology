/-
Curves that meet a set in at most two points.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card

/-!
# Three points of a curve

* `KnotContact.encard_inter_range_le_two`: a curve meets a set at most twice if it meets it at most
  once after each of its points in the set.
-/

namespace KnotContact

/-- A curve that meets a set at most once after each of its points in the set meets it in at most two
points. -/
theorem encard_inter_range_le_two {α : Type*} {S : Set α} {f : ℝ → α}
    (h : ∀ {u v w}, f u ∈ S → f v ∈ S → f w ∈ S → u < v → u < w → v = w) :
    (S ∩ Set.range f).encard ≤ 2 := by
  by_contra hx
  obtain ⟨t, ht, h3⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 hx))
  obtain ⟨y₁, y₂, y₃, h12, h13, h23, rfl⟩ := Set.encard_eq_three.1 h3
  obtain ⟨m1, a, rfl⟩ := ht (.inl rfl)
  obtain ⟨m2, b, rfl⟩ := ht (.inr (.inl rfl))
  obtain ⟨m3, c, rfl⟩ := ht (.inr (.inr rfl))
  have hab : a ≠ b := fun e => h12 (congrArg f e)
  have hac : a ≠ c := fun e => h13 (congrArg f e)
  have hbc : b ≠ c := fun e => h23 (congrArg f e)
  rcases hab.lt_or_gt with h1 | h1 <;> rcases hac.lt_or_gt with h2 | h2
  · exact hbc (h m1 m2 m3 h1 h2)
  · exact hab (h m3 m1 m2 h2 (h2.trans h1))
  · exact hac (h m2 m1 m3 h1 (h1.trans h2))
  · rcases hbc.lt_or_gt with h3 | h3
    · exact hac (h m2 m1 m3 h1 h3)
    · exact hab (h m3 m1 m2 h2 h3)

end KnotContact
