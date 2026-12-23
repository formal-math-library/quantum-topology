/-
Heights of crossingless matchings, in two versions.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.MatchingHeight
import Canon.Lemmas.Links3.Proofs.Khovanov.MatchingArcs
import Canon.Published3.Khovanov.MatchingHeight

/-!
# Heights of crossingless matchings

The proofs about the arc algebra write a crossingless matching of a finite linearly ordered set as
a function `g` that takes each point to its partner, with the height `NoncrossingMatching.height g`.
After the points are numbered from the left this is the official height,
`Published3.matchingHeight`.

## Main results

* `Published3.Links.MatchingHeight.height_partner`: the heights of a matching of `2 n` points.
* `Published3.Links.MatchingHeight.exists_height_eq`: the same for any linearly ordered set.
-/

open KhovanovArc NoncrossingMatching

namespace Published3.Links.MatchingHeight

variable {n : ℕ}

/-- **The height of a matching after a point is the same.** -/
theorem height_partner (a : Matching n) (i : Fin (2 * n)) :
    height a.partner i = matchingHeight a i :=
  rfl

/-- Let `g` pair the points of a linearly ordered set without crossings, and let `e` number these
points from the left.  Then `g` is a crossingless matching of the numbers, with the same heights. -/
theorem exists_height_eq {α : Type*} [LinearOrder α] [Fintype α] {g : α → α}
    (hg : IsNoncrossing g) (e : α ≃o Fin (2 * n)) :
    ∃ a : Matching n, ∀ p, a.partner (e p) = e (g p) ∧ height g p = matchingHeight a (e p) := by
  obtain ⟨a, ha⟩ := (MatchingArcs.isNoncrossing_iff _).1 (hg.conj e)
  have hp : ∀ p, a.partner (e p) = e (g p) := fun p => by simp [ha]
  refine ⟨a, fun p => ⟨hp p, ?_⟩⟩
  refine Finset.card_equiv e.toEquiv fun q => ?_
  simp [hp]

end Published3.Links.MatchingHeight
