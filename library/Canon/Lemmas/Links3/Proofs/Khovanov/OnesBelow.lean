import Canon.Lemmas.Khovanov.ColourCycle.Root
import Canon.Published3.Khovanov.EdgeSign

/-!
# The crossings before a crossing in a list

The proof that a tree of pieces gives a cycle in Lee's complex lists the crossings of a diagram and
counts those that are smaller than a crossing and carry the 1-smoothing
(`KhovanovB.ColourCycle.onesBelow`).  This number is the official exponent of the sign of an edge
of the cube, for the cube whose coordinates are the members of the list.
-/

namespace Published3.Links.OnesBelow

open KhovanovB.ColourCycle Khovanov

/-- **The exponent of the sign of an edge.** For a list without repetitions and one of its members
`c`, the proofs count the members before `c` that are 1-smoothed; this is the official exponent for
the cube whose coordinates are the members of the list. -/
theorem onesBelow_eq_edgeSignExponent {L : List ℕ} (hL : L.Nodup) (s : ℕ → Bool) {c : ℕ}
    (hc : c ∈ L) :
    onesBelow L s c = edgeSignExponent (fun k : {k // k ∈ L} => s k) ⟨c, hc⟩ := by
  rw [onesBelow, List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hL.filter _),
    edgeSignExponent, ← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext k
  simp [and_comm, and_assoc]

end Published3.Links.OnesBelow
