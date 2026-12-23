/-
One-forms that are closed near the rims of the discs across a flow.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Insert
import Canon.Manifold.DifferentialForm

/-!
# Flattened one-forms

Let the flow with discs lie in the kernel of the differential of a one-form `l`.  When the flow is
changed in thin tubes about the rims of the discs, this is so for the changed flow only where `l` is
closed.  So `l` is flattened near the rims first, at the cost of what it is inside the boxes.

## Main definitions

* `FurtherProofs.TautFoliation.IsFlattened D l l₀ s`: the form `l₀` is `l` flattened near the
  rims.
-/

open Canon
open FurtherProofs.TautFoliation.RimField
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.TautFoliation

/-- The one-form `l₀` is closed where the squared distance from the axis of a disc is nearly one.
Off the inner parts of the boxes, which lie within and are lower than the charts, its differential
is a non-negative multiple of that of `l`. -/
structure IsFlattened {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {N : ℕ} (D : FlowDiscs M N)
    (l l₀ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (s : ℝ) : Prop where
  isSmoothForm : Manifold.IsSmoothForm (𝓡 3) l₀
  extDeriv_eq_zero : ∀ i, ∀ x ∈ (D.chart i).source, |D.chart i x 2| ≤ D.halfHeight →
    |D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2 - 1| ≤ s → Manifold.extDeriv (𝓡 3) l₀ x = 0
  exists_smul : ∀ x, (∀ i, x ∈ (D.chart i).source → |D.chart i x 2| ≤ 3 / 4 * D.halfHeight →
    1 - s ≤ D.chart i x 0 ^ 2 + D.chart i x 1 ^ 2) →
      ∃ u : ℝ, 0 ≤ u ∧ Manifold.extDeriv (𝓡 3) l₀ x = u • Manifold.extDeriv (𝓡 3) l x

end FurtherProofs.TautFoliation

end
