/-
The core of a chart with its boundary part, and polyhomogeneous functions on it.
-/
import Canon.Gauge.NahmPole.PolyhomogeneousFields
import Canon.Lemmas.Gauge.NahmPole.Overlap

/-!
# The core of a chart with its boundary part

* `FurtherNotions.NahmPole.exists_isOpen_coreDomain`: it is relatively open in `y ≥ 0`.
* `KapustinWitten.IsPolyhomogeneousOn.open_inter`: polyhomogeneity on a smaller set.
-/

open Set
open scoped Manifold ContDiff Bundle

noncomputable section

universe w

namespace FurtherNotions.NahmPole

open KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The core with its boundary part is relatively open in `y ≥ 0`. -/
theorem exists_isOpen_coreDomain (𝒰 : Atlas P o) (c : Fin 𝒰.size) :
    ∃ O, IsOpen O ∧ 𝒰.coreDomain c = O ∩ {z | 0 ≤ z 3} := by
  obtain ⟨D, hD, hDeq⟩ := exists_isOpen_domain_eq (𝒰.chart c)
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1
    (contMDiffOn_param (𝒰.isOrientedChart c).1).continuousOn (𝒰.core c) (𝒰.isOpen_core c)
  refine ⟨V ∩ D, hV.inter hD, ?_⟩
  rw [Atlas.coreDomain, inter_comm, hVeq, hDeq, inter_assoc]

/-- Polyhomogeneity passes to relatively open subsets. -/
theorem _root_.KapustinWitten.IsPolyhomogeneousOn.open_inter {S V : Set Coord} {f : Coord → E}
    (hV : IsOpen V) (hf : IsPolyhomogeneousOn S f) : IsPolyhomogeneousOn (V ∩ S) f := by
  obtain ⟨⟨U, hU, hS⟩, hfs, I, c, hfin, hc, hexp⟩ := hf
  refine ⟨⟨V ∩ U, hV.inter hU, by rw [hS, inter_assoc]⟩,
    hfs.mono (inter_subset_inter_left _ inter_subset_right), I, c, hfin,
    fun q hq => (hc q hq).mono fun x hx => hx.2, fun M l z₀ hz₀ h0 => ?_⟩
  obtain ⟨C, hC⟩ := hexp M l z₀ hz₀.2 h0
  exact ⟨C, hC.filter_mono (nhdsWithin_mono _ (inter_subset_inter_left _ inter_subset_right))⟩

end FurtherNotions.NahmPole

end
