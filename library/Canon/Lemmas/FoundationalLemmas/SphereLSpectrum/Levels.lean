import Canon.AlgebraicTopology.Spectrum.Basic

/-!
# The levels of the complete indexing set

An abbreviation for the indexing set of all finite-dimensional subspaces of `U`, used in the
statements about the sphere `𝕃`-spectrum.

## Main definitions

* `FoundationalLemmas.SphereLSpectrum.allLevels`: the indexing set.
-/

universe u

namespace FoundationalLemmas.SphereLSpectrum

/-- All finite-dimensional subspaces of `U`, as an indexing set. -/
abbrev allLevels (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] :
    CoordinateFree.IndexingSet U :=
  CoordinateFree.IndexingSet.univ

end FoundationalLemmas.SphereLSpectrum
