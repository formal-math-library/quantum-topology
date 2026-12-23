/-
Joining the strands of finite sums of chord diagrams: the map of the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.StrandChord.Join
import Canon.Published2.StrandJoin

/-!
# Joining the strands of sums of chord diagrams

The proofs join the strands of sums of chord diagrams along lists that name the old strands which a
new strand runs through.  It is the official joining of strands `Published2.StrandJoin.join`, which
is told for every old strand which piece of which new strand it becomes.
-/

noncomputable section

namespace Published2.Links.StrandWords

open Canon.FiniteType (ChordSum)
open Canon.FiniteType.Gluing (IsGluing)

/-- **Joining strands agrees with the official joining.**  Let the lists `q` name every old strand
once, with a direction.  Then every old strand `s` is the piece number `(p s).2` of the new strand
`(p s).1`, run through downwards when `r s` is true, for some `p` and `r`.  Joining a sum of chord
diagrams along `q` is joining it officially with the places `p` and the directions `r`. -/
theorem exists_chordSumEquiv_join_eq (R : Type*) [CommRing R] {l m : ℕ}
    {q : Fin l → List (Fin m × Bool)} (hq : IsGluing q) :
    ∃ (p : Fin m ↪ Fin l × ℕ) (r : Fin m → Bool), IsPlacement q p r ∧ ∀ x : ChordSum R m,
      chordSumEquiv R l (ChordSum.join hq x) =
        Published2.StrandJoin.join R p r (chordSumEquiv R m x) := by
  obtain ⟨p, r, h⟩ := exists_isPlacement hq
  exact ⟨⟨p, h.injective⟩, r, h, chordSumEquiv_join R h hq⟩

end Published2.Links.StrandWords

end
