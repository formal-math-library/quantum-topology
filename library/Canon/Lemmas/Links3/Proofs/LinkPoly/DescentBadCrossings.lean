import Canon.Lemmas.Links3.Proofs.LinkPoly.DescentDiagrams
import Canon.Published3.Diagram.BadCrossings

/-!
# The bad crossings of the descent

The construction of the HOMFLY-PT polynomial in
`FurtherProofs.RationalSurgery.LinkPoly.Descent` gives a time to each passage of a strand through
a crossing. These times increase along the walk from ordered base points
(`Published3.Links.Descent.isMarking_iff`), and the bad crossings for the times are the official
ones for the base points.

## Main results

* `isBad_iff`: a crossing is bad for the times exactly if it is bad for the base points.
* `badSet_eq`, `exists_badSet_eq`: the sets of bad crossings.
-/

namespace Published3.Links.Descent

open Diagram FurtherProofs.RationalSurgery.LinkPoly

variable {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} {l : List X.1.Dart}

/-- **Bad crossings.** If the times increase along the walk from the base points, the crossings that
are bad for the times are those that are bad for the base points. -/
theorem isBad_iff (hl : IsBasePoints X.1 X.2 l)
    (ht : (passages X.1 l).Pairwise fun a b => t a < t b) (c : X.1.Crossing) :
    Descent.IsBad X t c ↔ c ∈ badCrossings X.1 l := by
  have hfirst : ∀ a, firstPassage X.1 l c = some a → a.1 = c ∧ X.2.out a = false ∧
      ∀ b : X.1.Dart, b.1 = c → X.2.out b = false → b ≠ a → t a < t b := fun a ha => by
    obtain ⟨hac, as, bs, hab, has⟩ := List.find?_eq_some_iff_append.1 ha
    refine ⟨by simpa using hac, (Ascending.mem_passages hl a).1 (by simp [hab]),
      fun b hbc hb hne => ?_⟩
    have hb := (Ascending.mem_passages hl b).2 hb
    rw [hab] at hb ht
    rcases List.mem_append.1 hb with h | h
    · simpa [hbc] using has b h
    · exact (List.pairwise_cons.1 (List.pairwise_append.1 ht).2.1).1 b
        ((List.mem_cons.1 h).resolve_left hne)
  rw [badCrossings, Finset.mem_filter, and_iff_right (Finset.mem_univ c)]
  constructor
  · rintro ⟨i, j, hi, hj, hio, hjo, h⟩
    obtain ⟨a, ha⟩ : ∃ a, firstPassage X.1 l c = some a := by
      rw [← Option.isSome_iff_exists, firstPassage, List.find?_isSome]
      exact ⟨_, (Ascending.mem_passages hl (c, i)).2 hi, by simp⟩
    obtain ⟨hac, hao, hlt⟩ := hfirst a ha
    refine ⟨a, ha, ?_⟩
    by_contra hu
    obtain rfl := (Ascending.existsUnique_arrival X.2 c true).unique
      ⟨hac, hao, by simpa using hu⟩ ⟨rfl, hi, hio⟩
    exact (hlt (c, j) rfl hj fun e => by simp [e, hio] at hjo).not_gt h
  · rintro ⟨a, ha, hu⟩
    obtain ⟨rfl, hao, hlt⟩ := hfirst a ha
    obtain ⟨b, ⟨hbc, hbo, hb⟩, -⟩ := Ascending.existsUnique_arrival X.2 a.1 true
    have hba := hlt b hbc hbo fun e => by simp [e, hu] at hb
    obtain ⟨c, i⟩ := b
    obtain rfl : c = a.1 := hbc
    exact ⟨i, a.2, hbo, hao, hb, hu, hba⟩

/-- **The set of the bad crossings** for the times is that for the base points. -/
theorem badSet_eq (hl : IsBasePoints X.1 X.2 l)
    (ht : (passages X.1 l).Pairwise fun a b => t a < t b) :
    Descent.badSet X t = badCrossings X.1 l :=
  Finset.ext fun c => Descent.mem_badSet.trans (isBad_iff hl ht c)

/-- For every marking the bad crossings are those for some ordered base points. -/
theorem exists_badSet_eq (h : Descent.IsMarking X t) :
    ∃ l, IsBasePoints X.1 X.2 l ∧ Descent.badSet X t = badCrossings X.1 l :=
  ((isMarking_iff X t).1 h).imp fun _ h => ⟨h.1, badSet_eq h.1 h.2⟩

end Published3.Links.Descent
