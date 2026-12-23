/-
The U-shaped arc of the half-plane is a trivial arc.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.EmptyTangle
import Canon.Lemmas.Links2.Proofs.StatedTangle.TrivialArcs
import Canon.Other.Proofs.Lemmas.Skein.StatedIsotopy.Arc

/-!
# The U-shaped arc

The bands which represent the U-shaped arc of the half-plane, with a state at each of its two ends,
form an official trivial arc with these states.

## Main results

* `Published2.Links.StatedTangle.exists_isTrivialArc_uStated`
-/

open Set Canon Canon.Skein Skein
open scoped Manifold

namespace Published2.Links.StatedTangle

/-- **The U-shaped arc** represents an official trivial arc with the same states. -/
theorem exists_isTrivialArc_uStated (ε ε' : ℤˣ) : ∃ T, Represents (uStated ε ε') T ∧
    StatedSkein.IsTrivialArc (Manifold.Orientation.ofOther (ManifoldOrientation.halfSpace 2))
      ε ε' T := by
  have : T2Space (EuclideanHalfSpace 2) := Topology.IsEmbedding.subtypeVal.t2Space
  obtain ⟨T, T', hT, hT', h⟩ := exists_isTrivialArcUnion _ (isCapExtension_capStated ε ε')
  obtain rfl := hT.isEmptyTangle_iff.1 ⟨rfl, rfl⟩
  exact ⟨T', hT'.of_isotopic (uStated_isIsotopic_capStated ε ε') (.refl _), h⟩

end Published2.Links.StatedTangle
