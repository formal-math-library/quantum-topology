/-
Balls of space in which a link is a picture of a crossing or of one of its smoothings.
-/
import Canon.Knot.Basic
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.Picture
import Canon.Skein.Module

/-!
# Balls of space in which a link is a given picture

## Main definition

* `FurtherProofs.SingularCube.IsBallSystem`: disjoint balls in each of which a link is one of the
  three pictures of a crossing and of its smoothings.
-/

open scoped Manifold

noncomputable section

namespace FurtherProofs.SingularCube

/-- The maps `φ i` are embeddings of space into itself with disjoint images, in which the link `K`
is the picture `s i`, continued by rays. -/
structure IsBallSystem {n : ℕ} {ι : Type*} (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (φ : ι → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (s : ι → ZMod 3) : Prop where
  isOrientedBall : ∀ i, Skein.IsOrientedBall (Manifold.Orientation.euclidean 3) (φ i)
  eq_of_apply_eq : ∀ i j p q, φ i p = φ j q → i = j ∧ p = q
  mem_iff : ∀ i q, φ i q ∈ K.carrier ↔ (Knot.saddleTurn (s i)).symm q ∈ longArcs

end FurtherProofs.SingularCube
