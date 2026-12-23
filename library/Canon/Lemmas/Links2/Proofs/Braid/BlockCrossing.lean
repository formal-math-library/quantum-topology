/-
The word of the crossing of two cables and the braid it stands for.
-/
import Canon.Lemmas.Braid.BandEmbedding
import Canon.Lemmas.Braid.HMWords

/-!
# The word of the crossing of two cables

The word `Garside.blockCrossingWord a m n` has letters indexed by natural numbers, so that it can be
read on any number of strands and in any group with a family of elements that satisfies the braid
relations. It is a word of the braid `Braid.blockCrossing m n`, placed on the strands
`a, …, a + m + n - 1`.

## Main results

* `evalWord_blockCrossingWord`: the value of the word is the image of the braid under the
  homomorphism that takes the generator `σ i` to the member `a + i` of the family.
* `evalWord_blockCrossingWord_σNat`: in the braid group on `m + n` strands it is the braid.
-/

namespace Published2.Links.BlockCrossing

open Braid (BraidGroup)

/-- **The word of the crossing of two cables.** Let `s` be a family of elements of a group `G` and
`f` a homomorphism of the braid group on `m + n` strands to `G` that takes the generator `σ i` to
`s (a + i)`. Then the value on `s` of the word of the crossing of a cable of `m` strands and a cable
of `n` strands, moved `a` places to the right, is the image of the braid in which these cables
cross. -/
theorem evalWord_blockCrossingWord {G : Type*} [Group G] (s : ℕ → G) (a m n : ℕ)
    (f : BraidGroup (m + n) →* G) (hf : ∀ i, f (BraidGroup.σ i) = s (a + i)) :
    Garside.evalWord s (Garside.blockCrossingWord a m n) = f (Braid.blockCrossing m n) := by
  rw [Garside.evalWord_blockCrossingWord, Braid.blockCrossing_eq_blockProd, ArtinFamily.blockProd,
    ArtinFamily.blockProd, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  refine (ArtinFamily.descProd_congr fun i hi => ?_).trans (ArtinFamily.map_descProd f _ n).symm
  have h : j + i < m + n - 1 := by have := List.mem_range.1 hj; omega
  simp only [ArtinFamily.shift_apply]
  rw [BraidGroup.σNat_of_lt h, hf]

/-- In the braid group on `m + n` strands the word of the crossing of two cables is a word of the
braid in which they cross. -/
theorem evalWord_blockCrossingWord_σNat (m n : ℕ) :
    Garside.evalWord (BraidGroup.σNat (m + n)) (Garside.blockCrossingWord 0 m n) =
      Braid.blockCrossing m n :=
  evalWord_blockCrossingWord _ 0 m n (MonoidHom.id _) fun i => by
    rw [zero_add, BraidGroup.σNat_val, MonoidHom.id_apply]

end Published2.Links.BlockCrossing
