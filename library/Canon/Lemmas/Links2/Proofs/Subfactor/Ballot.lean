import Canon.Lemmas.Subfactor.Chirality.JonesDimension
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Ballot numbers

The proofs define the ballot numbers by a recursion. They count the walks of Mathlib on the
half-line graph with the vertices `0, 1, 2, …`.

## Main result

* `Published2.Links.Subfactor.encard_walk_eq_ballot`
-/

open Set SimpleGraph

namespace Published2.Links.Subfactor

private theorem adj_iff {a b : ℕ} : (hasse ℕ).Adj a b ↔ a + 1 = b ∨ b + 1 = a := by
  simp [hasse]

/-- Walks to the origin. -/
private theorem encard_walk_zero (k : ℕ) : ∀ s : ℕ,
    {p : (hasse ℕ).Walk s 0 | p.length = k}.encard = LambdaLattice.ballot k s := by
  induction k with
  | zero =>
    rintro (_ | s)
    · rw [Walk.setOfPred_length_eq_zero, encard_singleton]
      rfl
    · rw [Walk.setOfPred_length_eq_zero_of_ne _ (Nat.succ_ne_zero s), encard_empty]
      rfl
  | succ k ih =>
    have hinj : ∀ {a b : ℕ} (h : (hasse ℕ).Adj a b),
        Function.Injective (Walk.cons h : (hasse ℕ).Walk b 0 → _) := fun h p q e => by simpa using e
    rintro (_ | s)
    · have h1 : (hasse ℕ).Adj 0 1 := adj_iff.2 (.inl rfl)
      have he : {p : (hasse ℕ).Walk 0 0 | p.length = k + 1} =
          Walk.cons h1 '' {p : (hasse ℕ).Walk 1 0 | p.length = k} := by
        ext p
        constructor
        · rcases p with _ | ⟨h, q⟩
          · exact fun hp => (Nat.succ_ne_zero k hp.symm).elim
          · intro hp
            obtain rfl := (adj_iff.1 h).resolve_right (Nat.succ_ne_zero _)
            exact ⟨q, Nat.succ_injective hp, rfl⟩
        · rintro ⟨q, hq, rfl⟩
          exact congrArg (· + 1) hq
      rw [he, (hinj h1).encard_image, ih]
      rfl
    · have h1 : (hasse ℕ).Adj (s + 1) s := adj_iff.2 (.inr rfl)
      have h2 : (hasse ℕ).Adj (s + 1) (s + 2) := adj_iff.2 (.inl rfl)
      have he : {p : (hasse ℕ).Walk (s + 1) 0 | p.length = k + 1} =
          Walk.cons h1 '' {p : (hasse ℕ).Walk s 0 | p.length = k} ∪
            Walk.cons h2 '' {p : (hasse ℕ).Walk (s + 2) 0 | p.length = k} := by
        ext p
        constructor
        · rcases p with _ | ⟨h, q⟩
          intro hp
          rcases adj_iff.1 h with rfl | h'
          · exact .inr ⟨q, Nat.succ_injective hp, rfl⟩
          · obtain rfl := Nat.succ_injective h'
            exact .inl ⟨q, Nat.succ_injective hp, rfl⟩
        · rintro (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩) <;> exact congrArg (· + 1) hq
      rw [he, encard_union_eq, (hinj h1).encard_image, (hinj h2).encard_image, ih, ih,
        LambdaLattice.ballot, Nat.cast_add]
      refine disjoint_left.2 ?_
      rintro _ ⟨q, -, rfl⟩ ⟨q', -, h⟩
      simpa using congrArg Walk.snd h

/-- **Ballot numbers**: the number of the proofs with the indices `k` and `s` is the number of walks
of length `k` from `0` to `s` on the half-line graph. -/
theorem encard_walk_eq_ballot (k s : ℕ) :
    {p : (hasse ℕ).Walk 0 s | p.length = k}.encard = LambdaLattice.ballot k s := by
  rw [← encard_walk_zero, ← Walk.reverse_injective.encard_image]
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (Walk.length_reverse q).trans hq
  · exact fun hp => ⟨p.reverse, (Walk.length_reverse p).trans hp, p.reverse_reverse⟩

end Published2.Links.Subfactor
