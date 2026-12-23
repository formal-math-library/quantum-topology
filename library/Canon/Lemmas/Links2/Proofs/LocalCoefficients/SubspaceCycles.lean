/-
Cycles and boundaries of a subspace with local coefficients of rank one.
-/
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.EdgeTwist
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.FiniteGeneration

/-!
# Cycles and boundaries of a subspace

A system of local coefficients of rank one is given in the proofs by a unit on each singular edge.
The cycles and the boundaries of the singular chains that lie in a subspace are the official ones.

## Main results

* `Published2.Links.LocalCoefficients.map_cyclesIn`: the cycles of a subspace.
* `Published2.Links.LocalCoefficients.map_boundariesIn`: the boundaries of the chains of a subspace.
-/

open Canon

namespace Published2.Links.LocalCoefficients

open Published2.LocalCoefficients

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] (θ : EdgeTwist X R) (A : Set X)

/-- The identification of the chains takes those that lie in a subspace onto the official ones. -/
theorem map_twistedWithin (k : ℕ) :
    (twistedWithin R A k).map (chainEquiv θ k).toLinearMap =
      chainsIn (ofUnits (edgeTwistEquiv θ)) A k := by
  rw [← chainsIn_comap_chainEquiv θ]
  exact Submodule.map_comap_eq_of_surjective (chainEquiv θ k).surjective _

/-- **The cycles of a subspace.**  The cycles that lie in a subset `A` of `X` are the chains of `A`
that are official cycles, in every degree. -/
theorem map_cyclesIn (k : ℕ) :
    (θ.cyclesIn A k).map (chainEquiv θ k).toLinearMap =
      chainsIn (ofUnits (edgeTwistEquiv θ)) A k ⊓ cycles (ofUnits (edgeTwistEquiv θ)) k := by
  cases k with
  | zero => exact (map_twistedWithin θ A 0).trans (inf_top_eq _).symm
  | succ k =>
    rw [← map_twistedWithin]
    ext c
    constructor
    · rintro ⟨z, ⟨hz, h⟩, rfl⟩
      refine ⟨⟨z, hz, rfl⟩, ?_⟩
      have h0 : θ.boundary k z = 0 := h
      exact (chainEquiv_boundary θ k z).symm.trans (by rw [h0, map_zero])
    · rintro ⟨⟨z, hz, rfl⟩, h⟩
      refine ⟨z, ⟨hz, (chainEquiv θ k).injective ?_⟩, rfl⟩
      exact (chainEquiv_boundary θ k z).trans (h.trans (map_zero _).symm)

/-- **The boundaries of a subspace.**  The boundaries of the chains that lie in a subset `A` of `X`
are the official boundaries of the chains of `A`, in every degree. -/
theorem map_boundariesIn (k : ℕ) :
    (θ.boundariesIn A k).map (chainEquiv θ k).toLinearMap =
      (chainsIn (ofUnits (edgeTwistEquiv θ)) A (k + 1)).map
        (boundary (ofUnits (edgeTwistEquiv θ)) k) := by
  rw [← map_twistedWithin, EdgeTwist.boundariesIn, ← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (Submodule.map · (twistedWithin R A (k + 1)))
    (LinearMap.ext (chainEquiv_boundary θ k))

end Published2.Links.LocalCoefficients
