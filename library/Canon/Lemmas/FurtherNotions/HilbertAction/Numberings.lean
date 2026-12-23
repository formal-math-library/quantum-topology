/-
The numberings of the boxes of a row.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.WellFounded

/-!
# Numberings of a chain of boxes

The boxes of a row, or of any chain, have one numbering in which the numbers decrease.
-/

namespace FurtherNotions.HilbertAction

open Finset

variable {N : ℕ} {b : ℕ → ℕ × ℕ}

/-- The boxes of a chain have a numbering with decreasing numbers. -/
theorem exists_numbering (hb : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, b i ≤ b j ↔ j ≤ i)
    {C : Finset (ℕ × ℕ)} (hC : C = (Icc 1 N).image b) :
    ∃ e : Icc 1 N ≃ ↥C, ∀ i, (e i : ℕ × ℕ) = b i := by
  subst hC
  refine ⟨Equiv.ofBijective (fun i => ⟨b i, mem_image_of_mem b i.2⟩) ⟨fun i j h => ?_, fun c => ?_⟩,
    fun i => rfl⟩
  · have h' : b i = b j := congrArg Subtype.val h
    exact Subtype.ext (le_antisymm ((hb _ j.2 _ i.2).1 h'.ge) ((hb _ i.2 _ j.2).1 h'.le))
  · obtain ⟨i, hi, e⟩ := mem_image.1 c.2
    exact ⟨⟨i, hi⟩, Subtype.ext e⟩

/-- The boxes of a chain have no other numbering with decreasing numbers. -/
theorem numbering_eq (hb : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, b i ≤ b j ↔ j ≤ i)
    {C : Finset (ℕ × ℕ)} (hC : C = (Icc 1 N).image b) (e : Icc 1 N ≃ ↥C)
    (he : ∀ i j, (e i : ℕ × ℕ) ≤ e j → j ≤ i) (i : Icc 1 N) : (e i : ℕ × ℕ) = b i := by
  obtain ⟨e', he'⟩ := exists_numbering hb hC
  have key : ∀ i j, (e'.symm (e j)) ≤ e'.symm (e i) ↔ j ≤ i := fun i j => by
    have h1 : ∀ i j, (e'.symm (e j)) ≤ e'.symm (e i) → j ≤ i := fun i j h => by
      refine he i j ?_
      have := (hb _ (e'.symm (e i)).2 _ (e'.symm (e j)).2).2 h
      rwa [← he', ← he', Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
    refine ⟨h1 i j, fun h => ?_⟩
    rcases le_total (e'.symm (e j)) (e'.symm (e i)) with h' | h'
    · exact h'
    · rw [le_antisymm h (h1 j i h')]
  have h2 : (⟨e.trans e'.symm, fun {a b} => key b a⟩ : Icc 1 N ≃o Icc 1 N) = OrderIso.refl _ :=
    Subsingleton.elim _ _
  have h3 : e'.symm (e i) = i := DFunLike.congr_fun h2 i
  rw [← he', ← h3, Equiv.apply_symm_apply, h3]

/-- The boxes of a chain have one numbering with decreasing numbers. -/
theorem card_numberings (hb : ∀ i ∈ Icc 1 N, ∀ j ∈ Icc 1 N, b i ≤ b j ↔ j ≤ i)
    {C : Finset (ℕ × ℕ)} (hC : C = (Icc 1 N).image b)
    {_ : Fintype {e : Icc 1 N ≃ ↥C // ∀ i j, (e i : ℕ × ℕ) ≤ e j → j ≤ i}} :
    Fintype.card {e : Icc 1 N ≃ ↥C // ∀ i j, (e i : ℕ × ℕ) ≤ e j → j ≤ i} = 1 := by
  obtain ⟨e, he⟩ := exists_numbering hb hC
  refine Fintype.card_eq_one_iff.2 ⟨⟨e, fun i j h => ?_⟩, fun e' => ?_⟩
  · rw [he, he] at h
    exact (hb _ i.2 _ j.2).1 h
  · exact Subtype.ext (Equiv.ext fun i => Subtype.ext
      ((numbering_eq hb hC e'.1 e'.2 i).trans (he i).symm))

end FurtherNotions.HilbertAction
