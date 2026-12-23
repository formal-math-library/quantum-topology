/-
Orbifolds of positive dimension have infinitely many points.
-/
import Canon.Lemmas.Manifold.InteriorInfinite
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Space
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.SmoothJet

/-!
# The number of points of an orbifold

The regular part of an orbifold is a manifold, and a manifold of positive dimension has infinitely
many points.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.infinite`
-/

open Set

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **Riemannian orbifolds of positive dimension** have infinitely many points. -/
theorem MetricFrame.infinite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [Nonempty X] {n : ℕ}
    (T : MetricFrame I X (n + 1)) : Infinite X := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (T.finrank_eq.trans_gt n.succ_pos)
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨u, hu⟩ := (dense_regular (I := I) (X := X)).nonempty_iff.2 ⟨lift x⟩
  have : Nonempty (RegularPart I X) := ⟨.below u hu⟩
  have := infinite_univ_iff.1 ((I.infinite_interior (M := RegularPart I X)).mono (subset_univ _))
  exact .of_injective (RegularPart.val (I := I)) RegularPart.isOpenEmbedding_val.injective

end FurtherProofs.Orbifold
