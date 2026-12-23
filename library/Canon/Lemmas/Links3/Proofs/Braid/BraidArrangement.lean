import Canon.Lemmas.Braid.DiscMotion.Chamber
import Canon.Published3.Braid.BraidArrangement

/-!
# Chambers of the braid arrangement and inversions

The set `Braid.chamber α` of `ℂⁿ` is the preimage of the official chamber under the real parts of
the coordinates.  The pairs of labels in `Braid.inversions α β` are listed in the order `α`, and the
official pairs in the order of the labels; as unordered pairs they are the same.

## Main results

In the namespace `Published3.Links.BraidArrangement`:

* `chamber_eq`: `Braid.chamber α` is the part of `ℂⁿ` over the chamber of `α`.
* `mem_inversions_iff`, `image_inversions`, `card_inversions`: the inversions agree.
-/

namespace Published3.Links.BraidArrangement

variable {n : ℕ}

/-- **The chambers agree**: `Braid.chamber α` consists of the points of `ℂⁿ` whose real parts lie in
the chamber of `α`. -/
theorem chamber_eq (α : Equiv.Perm (Fin n)) :
    Braid.chamber α = (fun z k => (z k).re) ⁻¹' braidChamber α :=
  Set.ext fun _ => mem_braidChamber_iff.symm

/-- **The inversions agree**: `(a, b)` belongs to `Braid.inversions α β`, where a pair is written in
the order `α`, exactly when `a` comes before `b` for `α` and the same pair, written in the order of
the labels, is an official inversion. -/
theorem mem_inversions_iff (α β : Equiv.Perm (Fin n)) (a b : Fin n) :
    (a, b) ∈ Braid.inversions α β ↔ α a < α b ∧ (min a b, max a b) ∈ inversions α β := by
  simp only [Braid.inversions, inversions, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases lt_trichotomy a b with h | rfl | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    simp only [h, true_and]
    omega
  · simp
  · rw [min_eq_right h.le, max_eq_left h.le]
    simp only [h, true_and]
    omega

/-- Writing the two labels of a pair in increasing order takes the set `Braid.inversions α β` onto
the set of the official inversions. -/
theorem image_inversions (α β : Equiv.Perm (Fin n)) :
    (Braid.inversions α β).image (fun p => (min p.1 p.2, max p.1 p.2)) = inversions α β := by
  ext ⟨i, j⟩
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hab, h⟩
    exact h ▸ ((mem_inversions_iff α β a b).1 hab).2
  · intro h
    have hij : i < j := (Finset.mem_filter.1 h).2.1
    rcases lt_or_gt_of_ne (α.injective.ne hij.ne) with h1 | h1
    · refine ⟨(i, j), (mem_inversions_iff α β i j).2 ⟨h1, ?_⟩, ?_⟩ <;>
        simp [hij.le, h]
    · refine ⟨(j, i), (mem_inversions_iff α β j i).2 ⟨h1, ?_⟩, ?_⟩ <;>
        simp [hij.le, h]

/-- The two sets of inversions have the same number of elements. -/
theorem card_inversions (α β : Equiv.Perm (Fin n)) :
    (Braid.inversions α β).card = (inversions α β).card := by
  rw [← image_inversions, Finset.card_image_of_injOn]
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  have h1 := ((mem_inversions_iff α β a b).1 hab).1
  have h2 := ((mem_inversions_iff α β c d).1 hcd).1
  simp only [Prod.mk.injEq] at h
  rcases le_total a b with h3 | h3 <;> rcases le_total c d with h4 | h4 <;>
    simp only [h3, h4, min_eq_left, min_eq_right, max_eq_left, max_eq_right] at h <;>
    obtain ⟨rfl, rfl⟩ := h
  exacts [rfl, absurd h1 h2.asymm, absurd h1 h2.asymm, rfl]

end Published3.Links.BraidArrangement
