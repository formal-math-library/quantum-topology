/-
Sets of cells of the grid without edge pinches.
-/
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Star
import Canon.Published2.Cubical.EdgePinch

/-!
# Sets of cells without edge pinches

The proofs on exteriors of lattice links ask, for two cells of a set that differ by one on two axes,
for a common neighbour in the set.  Read on the coordinates of the cells this is the official
condition that the set is not pinched along an edge.

## Main results

* `Published2.Links.Cubical.hasNoPinch_iff`
-/

open Canon.GridPoint Function

namespace Published2.Links.Cubical

/-- A coordinate replaced by one that differs by a given number. -/
theorem update_eq_add_single {ι : Type*} [DecidableEq ι] (c : ι → ℤ) (i : ι) {m r : ℤ}
    (h : m = c i + r) : update c i m = c + Pi.single i r := by
  subst h
  ext l
  by_cases hl : l = i
  · subst hl
    simp
  · simp [hl]

/-- **Two cells that differ by one on two axes have a common neighbour in the set exactly when the
set is not pinched along an edge.** -/
theorem hasNoPinch_iff (Q : Finset Canon.GridPoint) :
    HasNoPinch Q ↔ Published2.Cubical.HasNoEdgePinch {v : Fin 3 → ℤ | ofCoord v ∈ Q} := by
  constructor
  · intro h c i j hij
    refine ⟨fun h₀ h₁ => ?_, fun h₀ h₁ => ?_⟩
    · have := h _ h₀ _ h₁ i j hij (by simp [hij]) (by simp [hij.symm])
        fun l hi hj => by simp [hi, hj]
      simp only [coord_ofCoord] at this
      rwa [update_eq_add_single c i (r := 1) (by simp [hij]),
        update_eq_add_single c j (r := 1) (by simp [hij.symm])] at this
    · have := h _ h₀ _ h₁ i j hij (by simp [hij]) (by simp [hij.symm])
        fun l hi hj => by simp [hi, hj]
      simp only [coord_ofCoord] at this
      rwa [update_eq_add_single _ i (r := -1) (by simp [hij]),
        update_eq_add_single _ j (r := 1) (by simp [hij.symm]), add_assoc, ← Pi.single_add,
        add_neg_cancel, Pi.single_zero, add_zero] at this
  · intro h c hc c' hc' i j hij hi hj hl
    obtain ⟨r, hr, hr'⟩ : ∃ r : ℤ, (r = 1 ∨ r = -1) ∧ coord c' i = coord c i + r :=
      ⟨_, eq_or_eq_neg_of_abs_eq hi, by ring⟩
    obtain ⟨s, hs, hs'⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ coord c' j = coord c j + s :=
      ⟨_, eq_or_eq_neg_of_abs_eq hj, by ring⟩
    have hv : coord c' = coord c + Pi.single i r + Pi.single j s := by
      ext l
      by_cases hli : l = i
      · subst hli
        simp [hr', hij]
      by_cases hlj : l = j
      · subst hlj
        simp [hs', hli]
      · simp [hl l hli hlj, hli, hlj]
    rw [update_eq_add_single _ i hr', update_eq_add_single _ j hs']
    have mem : ∀ {v w : Fin 3 → ℤ}, ofCoord v ∈ Q → v = w → ofCoord w ∈ Q := fun h e => e ▸ h
    replace hc : ofCoord (coord c) ∈ Q := hc
    replace hc' : ofCoord (coord c + Pi.single i r + Pi.single j s) ∈ Q := hv ▸ hc'
    generalize coord c = u at *
    rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
    · exact (h u i j hij).1 hc hc'
    all_goals simp only [Pi.single_neg, ← sub_eq_add_neg] at hc' ⊢
    · exact ((h (u - Pi.single j 1) i j hij).2 (mem hc' (by abel)) (mem hc (by abel))).symm.imp
        (mem · (by abel)) id
    · exact ((h (u - Pi.single i 1) i j hij).2 (mem hc (by abel)) hc').imp id (mem · (by abel))
    · exact ((h (u - Pi.single i 1 - Pi.single j 1) i j hij).1 hc' (mem hc (by abel))).symm.imp
        (mem · (by abel)) (mem · (by abel))

end Published2.Links.Cubical
