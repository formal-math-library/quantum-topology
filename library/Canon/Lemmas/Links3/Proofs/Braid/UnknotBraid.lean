import Canon.Braid.Torus
import Canon.Lemmas.Braid.SignedSkein

/-!
# The standard braid of the unknot

`Braid.SignedSkein.unknotBraid n` is defined by recursion: each step stabilises the braid on one
strand less. It is the product of all Artin generators on `n` strands in increasing order, the
official torus braid with one twist.
-/

namespace Published3.Links

open Braid BraidGroup

/-- **The standard braid of the unknot** on `n` strands is the official torus braid with one
twist. -/
theorem unknotBraid_eq_torusBraid (n : ℕ) : SignedSkein.unknotBraid n = torusBraid n 1 := by
  rw [torusBraid, zpow_one]
  induction n using SignedSkein.unknotBraid.induct with
  | case1 => rfl
  | case2 => rfl
  | case3 m ih =>
    rw [SignedSkein.unknotBraid, ih, map_list_prod, List.map_map]
    change _ = ((List.finRange (m + 1)).map _).prod
    rw [List.finRange_succ_last, List.map_append, List.prod_append, List.map_map]
    congr 1

/-- The standard braid is Markov equivalent to the braid on one strand, whose closure is the
unknot. -/
theorem markovEquiv_unknotBraid (n : ℕ) :
    MarkovEquiv ⟨1, 1⟩ ⟨n + 1, SignedSkein.unknotBraid (n + 1)⟩ := by
  induction n with
  | zero => exact .refl _
  | succ n ih => exact ih.trans (.rel _ _ (MarkovMove.stab _))

end Published3.Links
