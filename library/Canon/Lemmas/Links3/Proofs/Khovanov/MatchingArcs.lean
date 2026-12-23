/-
Circles and nested arcs of crossingless matchings, in two versions.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ClosingColour
import Canon.Lemmas.Khovanov.ArcAlgebra.MatchingNesting
import Canon.Published3.Khovanov.MatchingCircle
import Canon.Published3.Khovanov.ParentArc

/-!
# Circles and nested arcs of crossingless matchings

Some proofs write a crossingless matching as a function `g` that takes each point to its partner.
For the points `0, …, 2 n - 1` these functions are the partner functions of the matchings
`KhovanovArc.Matching n`, and with them the circles of two matchings and the parent of an arc are
the official ones.

## Main results

* `isNoncrossing_iff`: the two kinds of matchings.
* `circleRelation_eq`, `isParentArc_iff`: circles and parents of arcs.
-/

open KhovanovArc NoncrossingMatching

namespace Published3.Links.MatchingArcs

variable {n : ℕ}

/-- A function pairs `2 n` points without crossings exactly when it is the partner function of a
crossingless matching. -/
theorem isNoncrossing_iff (g : Fin (2 * n) → Fin (2 * n)) :
    IsNoncrossing g ↔ ∃ a : Matching n, a.partner = g := by
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨Sum.elim (fun j => j.elim0) fun i => .inr (g i), ?_, ?_, ?_⟩, rfl⟩,
    fun ⟨a, ha⟩ => ha ▸ a.isNoncrossing_partner⟩
  · rintro (j | i)
    · exact j.elim0
    · exact congrArg _ (h1 i)
  · rintro (j | i)
    · exact j.elim0
    · exact fun h => h2 i (Sum.inr_injective h)
  · rintro (j | x) (j | y) h h' h''
    · exact j.elim0
    · exact j.elim0
    · exact j.elim0
    · refine h3 (g y) (g x) ?_ ?_ ?_
      all_goals
        have hpos (i : Fin (2 * n)) : TemperleyLiebB.boundaryPos (m := 0) (Sum.inr i) =
          0 + (2 * n - 1 - i.val) := rfl
        simp only [Sum.elim_inr, hpos, h1] at h h' h'' ⊢
        omega

/-- **The circles of two matchings are the same.** -/
theorem circleRelation_eq (a b : Matching n) :
    Khovanov.circleRelation a b = circleSetoid a.partner b.partner :=
  rfl

/-- **The parent of an arc is the same.** -/
theorem isParentArc_iff (a : Matching n) (i j : Fin (2 * n)) :
    Khovanov.IsParentArc a i j ↔ IsParentArc a.partner i j := by
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h⟩
    exact ⟨h1, h2, h3, fun k hik hkj hj hk =>
      h k ⟨⟨hik, hkj.trans (h2.trans hj), hk⟩, hkj, h2, hj⟩⟩
  · rintro ⟨h1, h2, h3, h⟩
    exact ⟨⟨h1, h2, h3⟩, fun k ⟨hik, hkj⟩ => h k hik.1 hkj.1 hkj.2.2 hik.2.2⟩

end Published3.Links.MatchingArcs
