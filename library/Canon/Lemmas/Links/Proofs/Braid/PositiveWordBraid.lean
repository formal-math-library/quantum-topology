import Canon.Lemmas.Braid.WordProblem

/-!
# The braid of a positive word

A word in the Artin generators without inverse letters represents an element
`Braid.PositiveBraidMonoid.mk` of the positive braid monoid, and an element
`Braid.positiveWordBraid` of the braid group. The comparison homomorphism, which embeds the monoid
in the group, carries one to the other.

## Main results

* `Published.Links.PositiveWordBraid.toBraidGroup_mk`: the two elements correspond.
* `Published.Links.PositiveWordBraid.toBraidGroup_eq_positiveWordBraid_iff`: no other element of the
  monoid corresponds to the braid of the word.
-/

namespace Published.Links.PositiveWordBraid

open _root_.Braid

variable {n : ℕ}

/-- The braid `Braid.positiveWordBraid u` of a positive word `u` is the image in the braid group of
the element `Braid.PositiveBraidMonoid.mk` of the positive braid monoid that `u` represents. -/
theorem toBraidGroup_mk (u : List (Fin (n - 1))) :
    PositiveBraidMonoid.toBraidGroup n (PositiveBraidMonoid.mk n (FreeMonoid.ofList u)) =
      positiveWordBraid u := by
  rw [PositiveBraidMonoid.toBraidGroup, PositiveBraidMonoid.lift_mk, FreeMonoid.lift_ofList]
  rfl

/-- The element that the positive word `u` represents is the only one in the positive braid monoid
whose image in the braid group is `Braid.positiveWordBraid u`. -/
theorem toBraidGroup_eq_positiveWordBraid_iff {x : PositiveBraidMonoid n}
    {u : List (Fin (n - 1))} :
    PositiveBraidMonoid.toBraidGroup n x = positiveWordBraid u ↔
      x = PositiveBraidMonoid.mk n (FreeMonoid.ofList u) := by
  rw [← toBraidGroup_mk]
  exact (PositiveBraidMonoid.injective_of_map_σ _ PositiveBraidMonoid.toBraidGroup_σ).eq_iff

end Published.Links.PositiveWordBraid
