import Canon.Lemmas.FloerAnalysis.IND.SectionUnit
import Mathlib.AlgebraicTopology.SimplicialObject.Basic
import Mathlib.Tactic.Have

/-!
# Sections that do not turn against each other

Let two sections of the fourth power of the tangent lines of a closed surface have finitely many
zeros.  If along each of finitely many curves one is the other times a positive function and a
phase that comes back to itself, then the windings of the two at their zeros, weighted by a
function that jumps only across these curves, have equal sums.
-/

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open Set Filter Topology Metric HeegaardFloer HeegaardFloer.ModelDisk

open scoped Manifold ContDiff Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {σ τ : S → ℂ}
  (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (IND.quarticComponent σ φ) φ.source)
  (hτ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
    ContinuousOn (IND.quarticComponent τ φ) φ.source)

include hσ hτ in
/-- The quotient of two sections is continuous where the first has no zero. -/
theorem continuousAt_section_div {p : S} (hp : σ p ≠ 0) :
    ContinuousAt (fun x => τ x / σ x) p := by
  set c := chartAt ℂ p
  have hs : c.source ∈ 𝓝 p := c.open_source.mem_nhds (mem_chart_source ℂ p)
  have hd : ∀ x ∈ c.source, deriv (c ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) ≠ 0 := fun x hx =>
    ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas x)
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source ℂ x) hx
  refine (((hτ c (IsManifold.chart_mem_maximalAtlas p)).continuousAt hs).div
    ((hσ c (IsManifold.chart_mem_maximalAtlas p)).continuousAt hs)
    (mul_ne_zero (pow_ne_zero _ (hd p (mem_chart_source ℂ p))) hp)).congr ?_
  filter_upwards [hs] with x hx
  exact mul_div_mul_left _ _ (pow_ne_zero _ (hd x hx))

include hσ in
/-- A section without zeros on a coordinate disc does not wind along its circle. -/
theorem hasWinding_section_zero {q : S} {r : ℝ} (hr : 0 < r)
    (hball : closedBall (chartAt ℂ q q) r ⊆ (chartAt ℂ q).target)
    (h0 : ∀ x ∈ (chartAt ℂ q).symm '' closedBall (chartAt ℂ q q) r, σ x ≠ 0) :
    HasWinding (fun z => IND.quarticComponent σ (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * z))) 0 := by
  set c := chartAt ℂ q
  have hm : MapsTo (fun z : ℂ => c q + r * z) (closedBall 0 1) (closedBall (c q) r) := fun z hz => by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (mem_closedBall_zero_iff.1 hz)
  exact hasWinding_zero_of_forall_ne_zero ((hσ c (IsManifold.chart_mem_maximalAtlas q)).comp
    ((c.continuousOn_symm.mono hball).comp (by fun_prop) hm)
    fun z hz => c.map_target (hball (hm hz))) fun z hz =>
    mul_ne_zero (pow_ne_zero _ (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _)
      (IsManifold.chart_mem_maximalAtlas q) (mem_chart_source ℂ _)
      (c.map_target (hball (hm hz))))) (h0 _ (mem_image_of_mem _ (hm hz)))

end FurtherProofs.DInvariant.FloerAnalysis
