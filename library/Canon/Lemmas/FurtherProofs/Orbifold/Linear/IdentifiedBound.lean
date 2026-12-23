/-
Bounds of the curvature of identified bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExtendSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Weitzenbock

/-!
# Bounds of the curvature of identified bundles

A bound of the curvature of a bundle over an orbifold holds for another bundle where the two are
identified with each other.

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsIdentification.norm_extDeriv_le`: the bound.
-/

open Set

noncomputable section

namespace FurtherProofs.Orbifold

/-- **A bound of the curvature** holds where the bundle is identified with another one. -/
theorem MetricBundle.IsIdentification.norm_extDeriv_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X]
    [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] [I'.Boundaryless] [T2Space X'] {n : ℕ}
    {T : MetricFrame I X n} {T' : MetricFrame I' X' n} {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V} {F' : MetricBundle T' V}
    {j : OpenPartialHomeomorph X' X} (hj : F'.IsIdentification F j) {N : ℝ}
    (h : F'.IsCurvatureBound N) {u : X → V} (hu : F.IsSmooth u) (i m : Fin n) {y : X}
    (hy : y ∈ j.target) : ‖F.extDeriv (F.gradient u) i m y‖ ≤ N * ‖u y‖ := by
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ j.source, j x = y := ⟨j.symm y, j.map_target hy, j.right_inv hy⟩
  obtain ⟨v, hv, h1⟩ := exists_isSmooth_eventuallyEq isClosed_singleton j.open_source
    (singleton_subset_iff.2 hx) fun z hz => (hj.isSmoothAt_comp_iff hz).2 (hu.isSmoothAt (j z))
  have h2 : v x = u (j x) := (h1 x rfl).self_of_nhds
  rw [extDeriv_gradient (hu.isSmoothAt _), ← hj.curvatureMap_eq hx, ← h2,
    ← extDeriv_gradient (hv.isSmoothAt x)]
  exact h.norm_extDeriv_le v hv i m x

end FurtherProofs.Orbifold
