/-
Charts around the common points of a pair of Lagrangians in a vector space.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Comparison
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ExistsChart
import Canon.Lemmas.FurtherTheory.SkeinFloer.EmbeddedPair

/-!
# Charts around the common points of two Lagrangians

Every common point of the two Lagrangians of a pair lies in a chart.

## Main results

* `FarTopology.SkeinFloer.ChartFamily.exists_chart`: the chart.
-/

open FurtherTheory.LagrangianFloer FurtherTheory.SkeinFloer Set Topology

namespace FarTopology.SkeinFloer.ChartFamily

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {L : PairData V}

/-- **Charts exist** around each common point of the two Lagrangians. -/
theorem exists_chart (x : L.intersection) :
    ∃ c : ChartFamily L, c.paramDim = 0 ∧ x ∈ range c.toIntersection := by
  obtain ⟨A, ι, s₀, s₁, H⟩ := exists_isEmbeddedPair L
  have hι := H.isSmoothEmbedding.isEmbedding
  have hmem (y : L.intersection) : ∃ z, ι z = y.1 :=
    mem_range.1 (H.range_eq ▸ L.fst_subset y.2.1)
  choose j hj using hmem
  have hcomp : ι ∘ j = Subtype.val := funext hj
  have hemb : IsEmbedding j := .of_comp (hι.continuous_iff.2 (hcomp ▸ continuous_subtype_val))
    hι.continuous (hcomp ▸ IsEmbedding.subtypeVal)
  have hI : IsIntersection A j := by
    refine ⟨hemb, Set.ext fun z => ⟨?_, fun h => ?_⟩⟩
    · rintro ⟨y, rfl⟩
      exact ⟨(H.mem_fst_iff _).2 (hj y ▸ y.2.1), (H.mem_snd_iff _).2 (hj y ▸ y.2.2)⟩
    · exact ⟨⟨ι z, (H.mem_fst_iff z).1 h.1, (H.mem_snd_iff z).1 h.2⟩, hι.injective (hj _)⟩
  have : Nonempty A.ambient := ⟨j x⟩
  refine (exists_chart_iff H hI hj).2 (fun y => ?_) x
  have h := hI.range_eq ▸ mem_range_self (f := j) y
  exact exists_LZeroChart A h.1 h.2

end FarTopology.SkeinFloer.ChartFamily
