/-
The symmetrization isomorphisms of the strands are the official symmetrization map.
-/
import Canon.Lemmas.Jacobi.Forest.StrutCommutator

/-!
# Symmetrization onto the strands

The proof of the formula for the Milnor invariants uses two isomorphisms: the symmetrization of
all the colours into `m` strands, and the same in the presence of an extra strand that keeps its
legs.  Both are the official map `Jacobi.symmetrization`, along the list of the `m` strands.

## Main results

* `Published3.Links.strandSymm_eq_symmetrization`: without the extra strand.
* `Published3.Links.starSymm_eq_symmetrization`: with the extra strand, which is left alone.
-/

noncomputable section

open Jacobi Jacobi.Forest

namespace Published3.Links

variable (k : Type*) [Field k] [CharZero k] (m : ℕ)

/-- The isomorphism from diagrams with free legs of `m` colours onto diagrams on `m` strands is
the official symmetrization map of all the strands. -/
theorem strandSymm_eq_symmetrization :
    (strandSymm k m).toLinearMap = symmetrization k (List.finRange m)
      (fun _ => SiteKind.asterisk) (fun _ => SiteKind.interval) (List.nodup_finRange m)
      (fun _ _ => ⟨rfl, rfl⟩) fun t ht => absurd (List.mem_finRange t) ht :=
  rfl

/-- The isomorphism that also keeps an extra strand is the official symmetrization map of the
first `m` strands; the extra strand is not in the list, so its legs stay in place. -/
theorem starSymm_eq_symmetrization :
    (starSymm k m).toLinearMap = symmetrization k ((List.finRange m).map Sum.inl)
      (starMixedKinds m) (starKinds m) (nodup_map_inl_finRange m) (starKinds_of_mem_map_inl m)
      (starKinds_of_notMem_map_inl m) :=
  rfl

end Published3.Links

end
