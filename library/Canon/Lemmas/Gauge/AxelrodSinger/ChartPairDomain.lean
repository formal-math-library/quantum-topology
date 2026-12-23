/-
The domain of the polar coordinates of pairs in a chart.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Interface

/-!
# The domain of polar coordinates

The pairs of points of an open set in the polar coordinates of a chart form an open set.

## Main results

* `Gauge.AxelrodSinger.isOpen_chartPairDomain`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The pairs in the polar coordinates form an open set. -/
theorem isOpen_chartPairDomain (x₀ : M) {U : Set M} (hU : IsOpen U) :
    IsOpen (chartPairDomain x₀ U) := by
  have hc : Continuous fun q : PolarSpace => (Manifold.polarMap q).2 := by
    simp only [Manifold.polarMap]; fun_prop
  have hT := (continuousOn_extChartAt_symm (I := 𝓡 3) x₀).isOpen_inter_preimage
    (isOpen_extChartAt_target x₀) hU
  have h := ((hT.preimage continuous_fst).inter (hT.preimage hc)).inter
    ((isOpen_compl_singleton (x := (0 : EuclideanSpace ℝ (Fin 3)))).preimage
      (continuous_snd.comp (continuous_snd (X := EuclideanSpace ℝ (Fin 3))
        (Y := ℝ × EuclideanSpace ℝ (Fin 3)))))
  convert h using 1
  ext q
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h3⟩, h2, h4⟩, h5⟩,
    fun ⟨⟨⟨h1, h3⟩, h2, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩⟩

end Gauge.AxelrodSinger

end
