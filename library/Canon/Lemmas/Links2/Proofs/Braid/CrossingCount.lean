import Canon.Bridge.Proofs.Export.FiniteType.CrossingCountOlder

/-!
# Crossing counts of coloured braids

`Canon.BraidGroup.crossingCount` and `Export.crossingCount` count the crossings of strands of two
given colours of a braid with their signs. They agree for every braid, colouring and pair of
colours.

## Main results

* `Published2.Links.CrossingCount.crossingCount_eq`
-/

namespace Published2.Links.CrossingCount

/-- **The crossing counts agree.** For every braid `β`, every colouring `f` of the positions and
every pair `z` of colours, equal or not, the two counts of the crossings of `β` between the colours
of `z` are equal, under the isomorphism of the braid groups that keeps the Artin generators. -/
theorem crossingCount_eq {n : ℕ} {κ : Type*} (β : Canon.BraidGroup n) (f : Fin n → κ)
    (z : Sym2 κ) : Canon.BraidGroup.crossingCount β f z =
      Export.crossingCount ((Bridge.Braid.groupEquiv n).symm β) f z := by
  rw [← Export.crossingCount_groupEquiv, MulEquiv.apply_symm_apply]

end Published2.Links.CrossingCount
