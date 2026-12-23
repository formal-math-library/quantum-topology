/-
Lemmas only: in fine samplings every square over the region is entered.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.NewSquares
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Zone.OldSquares

/-!
# The split of a collared region is entered

A square of the split with a side over the region is a subsquare of a face of the region or a new
square, and in fine samplings both kinds are entered.

## Main results

* `FloerLinks.Lattice.splitZoneEntered`
-/

noncomputable section

namespace FloerLinks.Lattice

/-- **In fine samplings the squares over a collared region are entered**, when the regions off
the slab model children. -/
theorem splitZoneEntered (hchild : ChildrenModelled) : SplitZoneEntered := by
  intro P φ ε N κ L c₀ e g hi
  have hold := hi.subsquares_entered
  refine ((hold.and (hi.newSquares_entered hchild hold)).and
    (holdsForFineSamplings_of_forall (Q := fun M _ _ _ => 1 ≤ M) 1 fun _ _ _ _ h => h)).mono ?_
  rintro M R δ l ⟨⟨hold, hnew⟩, hM⟩ L' K S next hS c₁ hK h hcol hc₁ ⟨t, ht⟩ ⟨up, hup⟩
  suffices IsEnteredAlways N L c₀ g M R δ l t from
    (this K S next hS c₁ hK h hcol hc₁).2
  by_cases htm : t ∈ (L.refined M).squares
  · obtain ⟨s, hs, hsub⟩ := (Layout.mem_refined hM t).1 htm
    refine hold s hs up ?_ t hsub
    rw [← hsub.coarseCube_cubeOn hM up]
    exact hc₁.trans ((Layout.sameRegion_refined_iff hM).1 hup)
  · exact hnew t ht htm

end FloerLinks.Lattice

end
