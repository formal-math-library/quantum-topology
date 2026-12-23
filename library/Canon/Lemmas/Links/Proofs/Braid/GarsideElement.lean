import Canon.Lemmas.Braid.Dehornoy.Arena
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Garside.PermBraid

/-!
# The Garside element of the positive braid monoid and of the braid group

The half twist of all strands is defined twice: as an element `Braid.PositiveBraidMonoid.delta n`
of the positive braid monoid, by ascending runs of generators, and as an element `Braid.garside n`
of the braid group, by descending runs. The comparison homomorphism, which embeds the monoid in the
group, carries one to the other.

## Main results

* `Published.Links.GarsideElement.toBraidGroup_delta`: the two elements correspond.
* `Published.Links.GarsideElement.toBraidGroup_eq_garside_iff`: no other positive braid does.
-/

namespace Published.Links.GarsideElement

open _root_.Braid

variable {n : ℕ}

/-- The comparison homomorphism keeps the generators with a natural number as their index, which
are trivial from `n - 1` on. -/
theorem toBraidGroup_gen (i : ℕ) :
    PositiveBraidMonoid.toBraidGroup n (Garside.IsArtinRel.gen (artinMonoidRel n) i) =
      BraidGroup.σNat n i := by
  obtain h | h := lt_or_ge i (n - 1)
  · rw [BraidGroup.σNat_of_lt h, ← PositiveBraidMonoid.toBraidGroup_σ,
      ← PositiveBraidMonoid.gen_val]
  · rw [BraidGroup.σNat_of_le h, Garside.IsArtinRel.gen, dif_neg h.not_gt]
    exact map_one (PositiveBraidMonoid.toBraidGroup n)

/-- The half twist `Braid.PositiveBraidMonoid.delta` of the positive braid monoid agrees with the
Garside element `Braid.garside` of the braid group, for every number of strands: the comparison
homomorphism that keeps the generators carries the first to the second. -/
theorem toBraidGroup_delta (n : ℕ) :
    PositiveBraidMonoid.toBraidGroup n (PositiveBraidMonoid.delta n) = garside n := by
  rw [garside_eq_halfTwist, ← funext toBraidGroup_gen]
  exact Garside.Perm.map_halfTwist (PositiveBraidMonoid.toBraidGroup n) _ _

/-- `Braid.PositiveBraidMonoid.delta n` is the only element of the positive braid monoid whose image
in the braid group is the Garside element `Braid.garside n`. -/
theorem toBraidGroup_eq_garside_iff {x : PositiveBraidMonoid n} :
    PositiveBraidMonoid.toBraidGroup n x = garside n ↔ x = PositiveBraidMonoid.delta n := by
  rw [← toBraidGroup_delta]
  exact (PositiveBraidMonoid.injective_of_map_σ _ PositiveBraidMonoid.toBraidGroup_σ).eq_iff

end Published.Links.GarsideElement
