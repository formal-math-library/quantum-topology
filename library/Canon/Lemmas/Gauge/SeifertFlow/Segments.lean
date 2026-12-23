/-
The costs of all segments of the chain of a flat connection on Seifert blocks.
-/
import Canon.Lemmas.Gauge.SeifertFlow.CrossingFlows
import Canon.Lemmas.Gauge.SeifertFlow.FlowExistsValue
import Canon.Lemmas.Gauge.SeifertFlow.FreeSegments
import Canon.Lemmas.Gauge.SeifertFlow.ScalarEnd

/-!
# The segments of the chain of a class

For a flat connection with the fibre data of a class the horizontal and short segments cost
nothing and a slide costs twice the sum of its steps. With the cost of the last segment, at an
irreducible connection without first cohomology and for a non-zero Euler number, this gives all
the costs that determine the flow modulo four.

## Main results

* `Gauge.SeifertFlow.segmentFlows_of_hasFibreData`: the costs.
-/

open Set Filter Topology Manifold3.SeifertBlocks Gauge.SeifertLeadingTerm
open scoped Manifold ContDiff Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 1 ≤ β i)

/-- **The segments of a class.** -/
theorem segmentFlows_of_hasFibreData
    {d : ℕ × (Fin 3 → ℕ)} (hd : d ∈ classes (fun i => (β i).toNat) (fun i => -α i))
    {A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hdA : B.HasFibreData A d) (hi : A.IsIrreducible)
    (hH1 : ∀ A : Connection (𝓡 3) M (Matrix.specialUnitaryGroup (Fin 2) ℂ), A.IsFlat →
      Subsingleton (A.twistedCohomology 1))
    (he : eulerSum (fun i => (β i).toNat) (fun i => -α i) ≠ 0) :
    SegmentFlows B (𝓝[>] (0 : ℝ))
      (fun ε => pairRealisation (stretchMetric B hβ ε) o MatrixValues)
      (connectionMatrixForm A) (fun i => d.2 i / 2) d.1 := by
  obtain ⟨hm, hv, -⟩ := mem_classes.1 hd
  have hu : ∀ i, d.2 i = 2 * (d.2 i / 2) + d.1 := fun i => by
    have := (hv i).2.2
    omega
  have he' : ∑ i, -(α i : ℚ) / β i ≠ 0 := by
    convert he using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have : ((β i).toNat : ℤ) = β i := Int.toNat_of_nonneg (by linarith [hβ i])
    rw [← Int.cast_natCast, this]
    push_cast
    ring
  obtain ⟨G, D, hG, hD, hread⟩ := exists_isFibreConstant_flat B hβ hA hu hdA
  exact
    { horizontal := fun k G' E E' f f' hG' hE hE' hf hf' =>
        eventually_horizontal B hβ hG hD hread hG' hE hE' hf hf'
      slide := fun k G' f f' hG' hf hf' =>
        eventually_slide_eq (hasZeroFlows B hβ) (hasCrossingFlows B hβ) hβ hm hG hD hread
          k G' f f' hG' hf hf'
      ending := fun s hs => eventually_flow_ending B hβ hA hi (hH1 A hA)
        (hH1 _ (isFlat_zero_smul A)) he' hG hD hread hs
      short := fun h1 c hc s hs => eventually_short B hβ hG hD hread h1 hc hs }

end Gauge.SeifertFlow

end
