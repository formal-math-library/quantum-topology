/-
Charts for graphs of differentials in the cotangent bundle of a complex vector space.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ChartPart
import Canon.Lemmas.FurtherTheory.LagrangianFloer.CotangentGraph

/-!
# Charts in the cotangent bundle of a vector space

## Main definitions

* `FurtherTheory.LagrangianFloer.Cotangent.chart`: a chart which contains the zero section over an
  open subset of `ℂⁿ` and the graph of the differential of a function on it.
-/

open TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer.Cotangent

variable {n : ℕ} {U : Opens (Coord n)} [Nonempty U] (f : HolomorphicOn U)

attribute [local instance] graphChartedSpace graph_isManifold

variable (S₀ : CanonicalRoot n (graph (zeroOn U))) (S₁ : CanonicalRoot n (graph f))

/-- The part of `T*ℂⁿ` over the open set is a chart of the pair. -/
def chart : LZeroChart (pair f S₀ S₁) where
  iso := OpenPartialHomeomorph.ofSet (Prod.fst ⁻¹' (U : Set (Coord n)))
    (U.isOpen.preimage continuous_fst)
  potential := f.1
  iso_mem_maximalAtlas := (contDiffGroupoid ω
    𝓘(ℂ, Coord n × Coord n)).mem_maximalAtlas_of_mem_groupoid (ofSet_mem_contDiffGroupoid _)
  iso_form_eq x _ v w := by
    rw [show ⇑(OpenPartialHomeomorph.ofSet _ _) = id from rfl, mfderiv_id]
    rfl
  iso_zero_mem a ha := ha
  iso_analyticOn := f.2
  iso_graph_mem q hq := hq
  iso_mem_fst_iff x hx := mem_graph_zeroOn.trans (and_iff_right hx)
  iso_mem_snd_iff x hx := and_iff_right hx

/-- The chart is unrestricted if the function vanishes at its critical points. -/
theorem chart_toChart (hf : ∀ q ∈ U, differential f.1 q = 0 → f.1 q = 0) :
    (chart f S₀ S₁).toChart = OpenPartialHomeomorph.ofSet (Prod.fst ⁻¹' (U : Set (Coord n)))
      (U.isOpen.preimage continuous_fst) :=
  (chart f S₀ S₁).toChart_eq_iso hf

end FurtherTheory.LagrangianFloer.Cotangent

end
