/-
Smooth families of sections over orbifolds: multiples and continuity.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Universal.Multiples
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity
import Canon.Lemmas.FurtherProofs.Orbifold.CompactSets
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.OrderSize

/-!
# Multiples and continuity of smooth families

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsSmoothFamily.eventually_orderSize_sub_le`: smooth
  families are continuous in the parameter, with all derivatives.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Manifold Filter

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {F : MetricBundle T V} {P : Type*} [NormedAddCommGroup P]
  [NormedSpace ℝ P] {U : Set P} {f : P → X → V}

/-- **Smooth families are continuous** in the parameter, with all derivatives on compact sets. -/
theorem IsSmoothFamily.eventually_orderSize_sub_le [I.Boundaryless] [FiniteDimensional ℝ V]
    (hU : IsOpen U) (hf : F.IsSmoothFamily U f) {p : P} (hp : p ∈ U) {K : Set X} (hK : IsCompact K)
    (m : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∀ x ∈ K, F.orderSize m (fun y => f q y - f p y) x ≤ ε := by
  obtain ⟨L, hL, -, h⟩ := exists_isCompact_cover (I := I) hK isOpen_univ (subset_univ K)
  filter_upwards [InstantonKnot.MetricBundle.IsSmoothFamily.isSmoothLimit hU hf hp L hL m ε hε,
    hU.mem_nhds hp] with q hq hq' x hx
  obtain ⟨y, hy, rfl⟩ := h hx
  rw [((hf.isSmooth hq').sub (hf.isSmooth hp)).orderSize_proj]
  exact hq y (interior_subset hy)

end FurtherProofs.Orbifold.MetricBundle
