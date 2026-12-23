/-
Smooth functions on a bifold in the charts.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Chosen

/-!
# Functions on a bifold in the charts

## Main result

* `FurtherProofs.Orbifold.Official.contDiffOn_comp_chart`: smooth functions on a bifold are smooth
  in the charts.
-/

open scoped ContDiff Manifold Topology
open Filter InstantonWeb GaugeAnalysis

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S} [LindelofSpace M] [T2Space M]

/-- Smooth functions on a bifold are smooth in the charts. -/
theorem contDiffOn_comp_chart {f : Bifold A → ℝ} (hf : IsSmoothFunction 𝓘(ℝ, Coord n) f)
    (i : A.Index) : ContDiffOn ℝ ∞ (fun x => f (A.chart i x)) (A.domain i) := fun x hx => by
  obtain ⟨U, ψ, hl, hxU, -⟩ := exists_toChosen hx
  have h1 := (hf.contMDiffAt (x := Over.mk (chosen i x).index (ψ x))).comp x
    (((Over.contMDiffOn_mk (chosen i x).index).contMDiffAt ((A.isOpen_domain _).mem_nhds
      (hl.2.2.1 hxU))).comp x (hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hxU)).contMDiffAt)
  refine (h1.contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hl.1.mem_nhds hxU] with y hy
  exact congrArg f (proj_mk_of_isLift hl hy).symm

end FurtherProofs.Orbifold.Official
