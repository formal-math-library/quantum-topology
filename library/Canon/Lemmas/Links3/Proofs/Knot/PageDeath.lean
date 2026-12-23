import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Basic
import Canon.Published3.Knot.PageMatching

/-!
# The death of an arc between two pages

Two pages of a movie differ by a death, `LowDimensionalTopology.Movie.IsDeath`, when two points change and
lose their partners.  For matchings without crossings this is the official death of an arc.

## Main results

* `Published3.Links.PageDeath.isDeath_iff`
-/

open Finset LowDimensionalTopology

namespace Published3.Links.PageDeath

variable {n : ℕ}

/-- **The death of an arc**: exactly two points change from the matching `P` to the matching `Q`,
and both are unmatched in `Q`, when one arc of `P` is missing in `Q` and the others are the same. -/
theorem isDeath_iff (P Q : NoncrossingMatching n) :
    Movie.IsDeath P.partner Q.partner ↔ P.IsDeath Q := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := card_pos.1 (h.1.symm ▸ two_pos)
    obtain ⟨he, hne⟩ := h.changed_eq P.partner_partner Q.partner_partner hi
    refine ⟨i, hne, h.2 i hi, h.2 _ (he ▸ by simp), fun k h1 h2 => ?_⟩
    by_contra hk
    have : k ∈ Movie.changed P.partner Q.partner := Movie.mem_changed.2 (Ne.symm hk)
    simp [he, h1, h2] at this
  · rintro ⟨i, h1, h2, h3, h4⟩
    have he : Movie.changed P.partner Q.partner = {i, P.partner i} := by
      ext k
      rw [Movie.mem_changed, mem_insert, mem_singleton]
      constructor
      · intro hk
        by_contra! h
        exact hk (h4 k h.1 h.2).symm
      · rintro (rfl | rfl)
        · rwa [h2]
        · rw [h3, P.partner_partner]
          exact h1.symm
    refine ⟨he ▸ card_pair h1.symm, fun p hp => ?_⟩
    rw [he, mem_insert, mem_singleton] at hp
    rcases hp with rfl | rfl
    exacts [h2, h3]

end Published3.Links.PageDeath
