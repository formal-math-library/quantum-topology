/-
The interiors of the components of a bounding 4-manifold as open fillings.
-/
import Canon.Lemmas.Manifold.EuclideanModel
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.OverVectorSpace

/-!
# Interiors of bounding manifolds

A part of a bounding manifold of dimension 4 whose boundary is a copy of a closed 3-manifold `Y`,
without this boundary, is a filling of `Y`: its end is the collar, the point at height `exp (-t)`
being at `t` on the line, so that `t → +∞` runs into the boundary.

## Main definitions

* `BordismPresentation.Signature.IsInterior W U e A j`: the filling `A` is, by `j`, the interior
  of the part `U` of `W`, whose boundary is parametrised by `e`.

## Main results

* `Manifold.exists_euclidean_oriented`: an oriented manifold without boundary over Euclidean
  space.
-/

open scoped Manifold ContDiff Topology
open Set Function TopologicalSpace

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

/-- An oriented manifold without boundary of dimension `n` is, by an orientation-preserving
diffeomorphism, a manifold over `ℝⁿ`. -/
theorem exists_euclidean_oriented {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {n : ℕ}
    (hn : Module.finrank ℝ E = n) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [BoundarylessManifold I M] (o : Manifold.Orientation I M) :
    ∃ (M' : Type) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M')
      (_ : IsManifold (𝓡 n) ∞ M') (o' : Manifold.Orientation (𝓡 n) M') (Φ : M ≃ₘ^∞⟮I, 𝓡 n⟯ M'),
      o.Preserves o' Φ := by
  obtain ⟨M', _, _, _, ⟨Ψ⟩⟩ :=
    exists_diffeomorph_euclideanSpace 𝓘(ℝ, E) hn ∞ (OverVectorSpace I M)
  obtain ⟨o', ho', -⟩ := Orientation.existsUnique_preserves_diffeomorph (by simp) o
    ((OverVectorSpace.diffeomorph I M ∞).trans Ψ)
  exact ⟨M', inferInstance, inferInstance, inferInstance, o', _, ho'⟩

end FurtherProofs.RationalSurgery.Manifold

end
