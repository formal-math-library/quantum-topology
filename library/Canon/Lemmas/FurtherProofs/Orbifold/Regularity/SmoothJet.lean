/-
The dimension of a Riemannian orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothJet
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic

/-!
# The dimension of a Riemannian orbifold

## Main result

* `FurtherProofs.Orbifold.MetricFrame.finrank_eq`.
-/

open Module

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

/-- The dimension of a Riemannian orbifold is the number of vectors of its frame. -/
theorem MetricFrame.finrank_eq [h : Nonempty X] (T : MetricFrame I X n) : finrank ℝ E = n :=
  have : Nonempty (OrbifoldSpace.Cover I X) := h.map OrbifoldSpace.lift
  T.cover.finrank_eq

end FurtherProofs.Orbifold
