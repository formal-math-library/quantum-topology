/-
Half systems: one member from each pair of opposite members of a finite set.
-/
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Order

/-!
# Half systems of a finite set

A finite subset `X` of a type with an involutive negation consists of the members of a family
and of some of their opposites, no member of the family being equal or opposite to another: one
member is chosen from each pair `{v, -v}` that meets `X`.  For a finite set of vectors that is
stable under negation and misses zero this is a choice of one vector from each pair of opposite
vectors.

## Main statements

* `Finset.exists_fin_ne_neg`: the family, indexed by `Fin n`.
-/

namespace Finset

variable {α : Type*} [InvolutiveNeg α]

/-- A finite set consists of the members of a family and of some of their opposites, no member
of the family being equal or opposite to another. -/
theorem exists_fin_ne_neg (X : Finset α) :
    ∃ (n : ℕ) (f : Fin n → α), (∀ i, f i ∈ X) ∧ (∀ i j, i ≠ j → f i ≠ f j ∧ f i ≠ -f j) ∧
      ∀ v ∈ X, ∃ i, v = f i ∨ v = -f i := by
  classical
  -- the members that are not above their opposite, unless the opposite is missing
  let R : Finset α := X.filter fun v => -v ∈ X → ¬ WellOrderingRel (-v) v
  let f : Fin R.card → α := fun i => (R.equivFin.symm i : α)
  have hmem : ∀ i, f i ∈ X ∧ (-f i ∈ X → ¬ WellOrderingRel (-f i) (f i)) := fun i =>
    Finset.mem_filter.mp (R.equivFin.symm i).2
  have hf : ∀ v (hv : v ∈ R), f (R.equivFin ⟨v, hv⟩) = v := fun v hv => by
    change ((R.equivFin.symm (R.equivFin ⟨v, hv⟩) : R) : α) = v
    rw [Equiv.symm_apply_apply]
  refine ⟨R.card, f, fun i => (hmem i).1, fun i j hij =>
    ⟨fun h0 => hij (R.equivFin.symm.injective (Subtype.ext h0)), fun h0 => ?_⟩, fun v hv => ?_⟩
  · have h1 := (hmem i).2 (by rw [h0, neg_neg]; exact (hmem j).1)
    have h2 := (hmem j).2 (by rw [← h0]; exact (hmem i).1)
    rw [h0, neg_neg] at h1
    rcases trichotomous_of WellOrderingRel (f j) (-f j) with h3 | h3 | h3
    · exact h1 h3
    · exact hij (R.equivFin.symm.injective (Subtype.ext (h0.trans h3.symm)))
    · exact h2 h3
  · by_cases hvR : v ∈ R
    · exact ⟨R.equivFin ⟨v, hvR⟩, Or.inl (hf v hvR).symm⟩
    · have h1 : -v ∈ X ∧ WellOrderingRel (-v) v := by
        by_contra hcon
        exact hvR (Finset.mem_filter.mpr ⟨hv, fun h2 h3 => hcon ⟨h2, h3⟩⟩)
      have hvR' : -v ∈ R := Finset.mem_filter.mpr ⟨h1.1, fun _ h3 => by
        rw [neg_neg] at h3
        exact asymm_of WellOrderingRel h1.2 h3⟩
      exact ⟨R.equivFin ⟨-v, hvR'⟩, Or.inr (by rw [hf _ hvR', neg_neg])⟩

end Finset
