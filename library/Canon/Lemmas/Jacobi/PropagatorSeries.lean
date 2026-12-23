/-
The series of configuration space integrals of a propagator exists and is unique.
-/
import Canon.Jacobi.ConfigurationSeries
import Canon.Lemmas.Jacobi.ConfigurationPartition
import Canon.Lemmas.Jacobi.PointClusters.Integrable

/-!
# The series of configuration space integrals of a propagator

The density of a graph without loops in a propagator is a form of top degree, absolutely
integrable near every configuration, so it has exactly one integral over the configurations, and
the propagator exactly one series.

## Main results

* `Jacobi.PropagatorSeries.existsUnique_isIntegralOverConfigurations`.
* `Jacobi.PropagatorSeries.existsUnique_isConfigurationSeries`.
-/

open Set Filter Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Jacobi.PropagatorSeries

open Diagram PointClusters ConfigurationPartition

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The density of a graph changes between products of charts as a form of top degree. -/
theorem isTopForm_configurationDensity (D : Diagram (Fin m) Empty)
    (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) :
    IsTopForm (D.configurationDensity η) := by
  intro c d x hc hd
  let y : Fin m → E3 := fun v => extChartAt (𝓡 3) (c v) (x v)
  have hy : y ∈ chartBox c := fun v => (extChartAt (𝓡 3) (c v)).map_source (hc v)
  have hxy : (fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) = x :=
    funext fun v => (extChartAt (𝓡 3) (c v)).left_inv (hc v)
  have hd' : ∀ v, (extChartAt (𝓡 3) (c v)).symm (y v) ∈ (extChartAt (𝓡 3) (d v)).source := fun v =>
    (congrFun hxy v).symm ▸ hd v
  have hφ := hasFDerivAt_change (d := d) hy hd'
  have hz : ∀ v, change c d y v ∈ (extChartAt (𝓡 3) (d v)).target := fun v =>
    (extChartAt (𝓡 3) (d v)).map_source (hd' v)
  have hsymm : (fun v => (extChartAt (𝓡 3) (d v)).symm (change c d y v)) = x := by
    refine (funext fun v => ?_).trans hxy
    exact (extChartAt (𝓡 3) (d v)).left_inv (hd' v)
  have hA : ∀ v, MDifferentiableAt 𝓘(ℝ, Fin m → E3) (𝓡 3)
      (fun w : Fin m → E3 => (extChartAt (𝓡 3) (d v)).symm (w v)) (change c d y) := fun v =>
    (((contMDiffOn_extChartAt_symm (n := ∞) (d v)).contMDiffAt
      ((isOpen_extChartAt_target (d v)).mem_nhds (hz v))).mdifferentiableAt (by simp)).comp
        (change c d y) (differentiableAt_apply v _).mdifferentiableAt
  have hB : ∀ v, (fun w : Fin m → E3 => (extChartAt (𝓡 3) (c v)).symm (w v)) =ᶠ[𝓝 y]
      (fun w : Fin m → E3 => (extChartAt (𝓡 3) (d v)).symm (w v)) ∘ change c d := fun v => by
    filter_upwards [((continuousOn_point c v).continuousAt ((isOpen_chartBox c).mem_nhds hy))
      |>.preimage_mem_nhds ((isOpen_extChartAt_source (d v)).mem_nhds (hd' v))] with w hw
    exact ((extChartAt (𝓡 3) (d v)).left_inv hw).symm
  have h := configurationDensity_chart D η c hy
  have h' := configurationDensity_chart D η d hz
  rw [mappedDensity_comp D η hA hφ.differentiableAt hB, hφ.fderiv, det_changeDeriv] at h
  simp only [hxy, hsymm] at h h'
  rw [Finset.prod_congr rfl fun v _ => congrArg (fun u => (tangentCoordChange (𝓡 3) (c v) (d v) u).det)
    (congrFun hxy v)] at h
  rw [h, h']
  ring

variable [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {e : E3 → M} {r : ℝ}
  {τ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ}

/-- The density of a graph without loops in a propagator is integrable near every
configuration. -/
theorem isLocallyIntegrable_configurationDensity (hη : IsPropagator o e r τ η)
    {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop) :
    IsLocallyIntegrable (D.configurationDensity η) :=
  fun c _ hy => exists_integrableOn_nhds hη hD c hy

variable [CompactSpace M] (o' : Manifold.Orientation (𝓡 3) M)

/-- **A graph without loops has exactly one integral.** -/
theorem existsUnique_isIntegralOverConfigurations (hη : IsPropagator o e r τ η)
    {D : Diagram (Fin m) Empty} (hD : D.HasNoLoop) :
    ∃! s, IsIntegralOverConfigurations o' (D.configurationDensity η) s :=
  ConfigurationPartition.existsUnique_isIntegralOverConfigurations o'
    (isTopForm_configurationDensity D η) (isLocallyIntegrable_configurationDensity hη hD)

/-- **A propagator has exactly one series of configuration space integrals.** -/
theorem existsUnique_isConfigurationSeries (hη : IsPropagator o e r τ η) :
    ∃! Z, Space.IsConfigurationSeries o η Z := by
  classical
  have hex : ∀ (d : ℕ) (D : Diagram (Fin (2 * d)) Empty), ∃ s,
      D.HasNoLoop → D.IsConfigurationIntegral o η s := fun d D => by
    by_cases hD : D.HasNoLoop
    · obtain ⟨s, hs, -⟩ := existsUnique_isIntegralOverConfigurations o hη hD
      exact ⟨s, fun _ => ⟨⟨e, r, τ, hη⟩, hD, hs⟩⟩
    · exact ⟨0, fun h => absurd h hD⟩
  choose I hI using hex
  let T : ℕ → Space ℝ Empty := fun d => (Diagram.namingCount d : ℝ)⁻¹ •
    ∑ᶠ D ∈ {D : Diagram (Fin (2 * d)) Empty | D.HasNoLoop}, I d D • Space.of ℝ (2 * d) D
  have hT : ∀ d, PowerSeries.coeff d (PowerSeries.mk T) ∈ Space.degreePart ℝ d := fun d => by
    rw [PowerSeries.coeff_mk]
    refine Submodule.smul_mem _ _ ?_
    exact finsum_mem_induction (· ∈ Space.degreePart ℝ d) (zero_mem _)
      (fun _ _ => add_mem) fun D _ => Submodule.smul_mem _ _
        (Space.of_mem_trivalentPart ℝ (2 * d) D)
  refine ⟨⟨PowerSeries.mk T, hT⟩, fun d => ⟨I d, fun D hD => hI d D hD, ?_⟩, fun Z hZ => ?_⟩
  · exact PowerSeries.coeff_mk d T
  · refine Subtype.ext (PowerSeries.ext fun d => ?_)
    obtain ⟨J, hJ, hcomp⟩ := hZ d
    refine hcomp.trans ((?_ : _ = T d).trans (PowerSeries.coeff_mk d T).symm)
    refine congrArg _ (finsum_mem_congr rfl fun D hD => ?_)
    rw [(existsUnique_isIntegralOverConfigurations o hη hD).unique (hJ D hD).2.2 (hI d D hD).2.2]

end Jacobi.PropagatorSeries

end
