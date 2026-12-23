/-
The universal connection at a point of a closed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Hessian.FourLaplacian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointClass

/-!
# The universal connection at a point of a closed four-manifold

The covariant Laplacians of the irreducible connections over a closed four-manifold have inverses.
So the horizontal vectors give a connection at each point.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.nonempty_pointConnection`: the connection.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {T : MetricFrame I M 4}

/-- The Laplacians of the irreducible connections over a closed four-manifold have inverses. -/
instance : T.HasGreen where
  exists_covDivergence_covForm_eq _ _ _ hA hirr hg h0 :=
    exists_covDivergence_covForm_eq_four hA hirr hg h0
  isSmoothFamily_of_covDivergence _ _ _ _ _ _ _ _ hU hB hirr hf h0 h :=
    isSmoothFamily_of_covDivergence_four hU hB hirr hf h0 h

/-- **The universal connection at a point** of a closed four-manifold. -/
theorem nonempty_pointConnection (F : QuaternionBundle T) (x : M) :
    Nonempty (F.PointConnection {A | F.IsConnection A ∧ F.IsIrreducible A} x) :=
  ⟨F.horizontalConnection x⟩

end FurtherProofs.InstantonKnot.QuaternionBundle
