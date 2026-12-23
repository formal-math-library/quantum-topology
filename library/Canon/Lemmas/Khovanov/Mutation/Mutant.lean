/-
Conway mutants in the 3-sphere as turned pairs.
-/
import Canon.Knot.Sphere
import Canon.Lemmas.Khovanov.Mutation.MutationAlong

/-!
# Conway mutants as turned pairs

Oriented links of the 3-sphere of which one is a Conway mutant of the other are isotopic to the
images of the two links of a turned pair in `ℝ³`.

## Main result

* `Knot.Link.IsMutant.exists_turnedPair`.
-/

open scoped Manifold EuclideanSpace
open Metric

noncomputable section

namespace Knot

namespace Link

/-- **Mutants are turned pairs.**  A link of the 3-sphere and a Conway mutant of it are isotopic
to the images of the two links of a turned pair, with their orientations. -/
theorem IsMutant.exists_turnedPair {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsMutant L') :
    ∃ M M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n,
      L.IsotopicB M.toSphere ∧ L'.IsotopicB M'.toSphere ∧ Nonempty (TurnedPair M M') := by
  obtain ⟨L₁, L₁', φ, a, hL, hmut, hL'⟩ := h
  obtain ⟨M, M', h1, h2, h3⟩ := hmut.exists_turnedPair
  exact ⟨M, M', hL.trans h1, hL'.symm.trans h2, h3⟩

end Link

end Knot
