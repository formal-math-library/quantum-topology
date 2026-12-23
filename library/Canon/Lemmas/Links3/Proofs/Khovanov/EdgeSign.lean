/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.ChainsBelow
import Canon.Published3.Khovanov.EdgeSign

/-!
# The signs of the edges of the cube

In the computation of the cohomology of a realisation the edge of the cube in the direction `i` has
the sign `-1` to the number of ones after `i`.  The official exponent counts the ones before `i`, so
the two signs agree for opposite orders of the coordinates.

## Main results

* `Published3.Links.EdgeSign.edgeSign_eq_edgeSignExponent`: the signs agree for opposite orders.
-/

open Canon.LinkHomology Canon.LinkHomology.RealizationCohomology

namespace Published3.Links.EdgeSign

/-- **The sign of an edge** is `-1` to the official exponent, for the opposite order of the
coordinates. -/
theorem edgeSign_eq_edgeSignExponent {n : ℕ} (v : CubeVertex n) (i : Fin n) :
    edgeSign v i =
      (-1) ^ Khovanov.edgeSignExponent (v ∘ OrderDual.ofDual) (OrderDual.toDual i) := by
  refine congrArg (fun s : Finset (Fin n) => (-1 : ℤ) ^ s.card) (Finset.ext fun b => ?_)
  refine Finset.mem_filter.trans (Iff.trans ?_ (Finset.mem_filter_univ (α := (Fin n)ᵒᵈ) b).symm)
  exact (and_congr_left' mem_vertexState).trans and_comm

end Published3.Links.EdgeSign
