/-
The trefoil is a Berge knot.
-/
import Canon.Lemmas.FurtherTheorems.BergeKnots.TrefoilSurgery
import Canon.FurtherTheorems.BergeKnots

/-!
# The trefoil is a Berge knot

The surgery on the trefoil with the framing of a surface of genus two that carries it is a lens
space of order `5`, and the class of the dual knot is prime to `5`.  All such classes are on Berge's
list.

## Main results

* `isBergeKnot_torusKnot_two_three`: the torus knot `T(2, 3)` is a Berge knot.
-/

namespace FurtherTheorems.BergeKnots

/-- **The trefoil is a Berge knot.** -/
theorem isBergeKnot_torusKnot_two_three : IsBergeKnot (Knot.torusKnot 2 3 (by decide)) := by
  obtain ⟨H₁, H₂, k, T, hH, hk, h₁, h₂, hT, M, i₁, i₂, i₃, oM, g, K', q, c, h, hg, hK', hF, hc,
    hq⟩ := exists_lensSpace_surgery_trefoil (b := corePoint) fun _ => rfl
  exact ⟨H₁, H₂, k, T, hH, hk, h₁, h₂, hT, M, i₁, i₂, i₃, K', 5, q, c, h, ⟨oM, g, hg, hK'⟩, hF,
    isBergePair_five hc, hq⟩

end FurtherTheorems.BergeKnots
