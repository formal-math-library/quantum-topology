/-
A compact piece of a curve is pushed off countably many curves by an ambient isotopy.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Pushing pieces of curves off countably many curves

In a manifold with a parametrisation `q` of an open set by an open subset `W` of a vector space
of dimension at least three, a compact piece `L` of a smooth curve in `W` can be pushed off a
closed set `Γ` which near it consists of countably many smooth curves, by an arbitrarily small
translation cut off outside a compact subset of `W`: the translations that fail form the image of
countably many open subsets of the plane.  A compact set which already misses `Γ` keeps missing
it after a small enough push.
-/

open scoped Manifold ContDiff Topology NNReal
open Set Function Filter

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A smooth function with compact support in an open set of a finite-dimensional space which is
one on a given compact subset of it. -/
theorem exists_cutoff_of_isCompact {L W : Set P} (hL : IsCompact L) (hW : IsOpen W)
    (hLW : L ⊆ W) :
    ∃ (ρ : P → ℝ) (C : Set P), ContDiff ℝ ∞ ρ ∧ IsCompact C ∧ C ⊆ W ∧
      (∀ z ∈ L, ρ z = 1) ∧ ∀ z, z ∉ C → ρ z = 0 := by
  obtain ⟨C, hC, hLC, hCW⟩ := exists_compact_between hL hW hLW
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, P)
    hL.isClosed hLC
  exact ⟨f, C, contMDiff_iff_contDiff.1 f.contMDiff, hC, hCW,
    fun z hz => hf1.self_of_nhdsSet z hz, hf0⟩

end FurtherProofs.RationalSurgery.Manifold
