/-
The derivative of an isotopy of an almost complex manifold in time and point.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Lemmas.FloerAnalysis.Orientation.FrameChange
import Canon.Lemmas.HeegaardFloer.Conjugation.ChartDerivatives

/-!
# The derivative of an isotopy

An isotopy of a manifold that is smooth in time and point together has derivatives that are smooth
in all variables in charts.  So the tangent maps form a continuous map of time and tangent vector.

## Main results

* `FurtherNotions.SignedEdges.contDiffAt_fderiv_isotopy`: the derivatives in charts.
* `FurtherNotions.SignedEdges.continuous_tangentMap_isotopy`: the tangent maps.
-/

open scoped Manifold ContDiff Topology
open Set Filter FloerAnalysis HeegaardFloer.Conjugation FloerAnalysis.Orientation

noncomputable section

namespace FurtherNotions.SignedEdges

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Ψ : ℝ → X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X}
  (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞ fun p : ℝ × X => Ψ p.1 p.2)

section Charts

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {x₀ x₁ : X} {τ : ℝ} {y : Fin d → ℂ}

include hΨ in
/-- The isotopy read in two charts is smooth in all variables. -/
theorem contDiffAt_chartMap_isotopy (hy : y ∈ chartMapDomain (E := Fin d → ℂ) (Ψ τ) x₀ x₁) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (Fin d → ℂ) => chartMap (E := Fin d → ℂ) (Ψ q.1) x₀ x₁ q.2)
      (τ, y) := by
  have h1 : ContMDiffAt 𝓘(ℝ, ℝ × (Fin d → ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) ∞
      (fun q : ℝ × (Fin d → ℂ) => (q.1, (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm q.2)) (τ, y) :=
    contDiff_fst.contMDiff.contMDiffAt.prodMk
      (((contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
        hy.1)).comp (τ, y) contDiff_snd.contMDiff.contMDiffAt)
  have h2 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₁)
      (Ψ τ ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y)) := contMDiffAt_extChartAt' hy.2
  exact contMDiffAt_iff_contDiffAt.1 (h2.comp (τ, y) ((hΨ _).comp (τ, y) h1))

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
include hΨ in
/-- The points that the isotopy keeps in a chart form an open set. -/
theorem eventually_mem_chartMapDomain (hy : y ∈ chartMapDomain (E := Fin d → ℂ) (Ψ τ) x₀ x₁) :
    ∀ᶠ q : ℝ × (Fin d → ℂ) in 𝓝 (τ, y),
      q.2 ∈ chartMapDomain (E := Fin d → ℂ) (Ψ q.1) x₀ x₁ := by
  have h0 : ContinuousAt (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y :=
    (continuousOn_extChartAt_symm x₀).continuousAt ((isOpen_extChartAt_target x₀).mem_nhds hy.1)
  have h1 : ContinuousAt (fun q : ℝ × (Fin d → ℂ) =>
      Ψ q.1 ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm q.2)) (τ, y) :=
    hΨ.continuous.continuousAt.comp_of_eq
      (continuousAt_fst.prodMk (h0.comp_of_eq continuousAt_snd rfl)) rfl
  filter_upwards [continuousAt_snd.preimage_mem_nhds ((isOpen_extChartAt_target x₀).mem_nhds hy.1),
    h1.preimage_mem_nhds ((chartAt (Fin d → ℂ) x₁).open_source.mem_nhds hy.2)] with q h h'
  exact ⟨h, h'⟩

include hΨ in
/-- The derivative of the isotopy in two charts is smooth in all variables. -/
theorem contDiffAt_fderiv_isotopy (hy : y ∈ chartMapDomain (E := Fin d → ℂ) (Ψ τ) x₀ x₁) :
    ContDiffAt ℝ ∞ (fun q : ℝ × (Fin d → ℂ) =>
      fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ q.1) x₀ x₁) q.2) (τ, y) :=
  ContDiffAt.fderiv (f := fun q : ℝ × (Fin d → ℂ) => chartMap (E := Fin d → ℂ) (Ψ q.1) x₀ x₁)
    (g := Prod.snd) (m := ∞) (n := ∞)
    ((contDiffAt_chartMap_isotopy hΨ hy).comp ((τ, y), y)
      (f := fun q : (ℝ × (Fin d → ℂ)) × (Fin d → ℂ) => (q.1.1, q.2))
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
    contDiff_snd.contDiffAt le_rfl

include hΨ in
/-- The derivative of the isotopy is continuous in all variables. -/
theorem continuous_tangentMap_isotopy : Continuous
    fun a : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
      (⟨Ψ a.1 a.2.1, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Ψ a.1) a.2.1 a.2.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X) := by
  refine continuous_iff_continuousAt.2 fun a => ?_
  obtain ⟨τ, p, v⟩ := a
  have hbase : Continuous fun a : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X => Ψ a.1 a.2.1 :=
    hΨ.continuous.comp (continuous_fst.prodMk
      ((FiberBundle.continuous_proj (Fin d → ℂ)
        (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).comp continuous_snd))
  have hproj : Continuous fun a : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X => a.2.1 :=
    (FiberBundle.continuous_proj (Fin d → ℂ)
      (TangentSpace 𝓘(ℝ, Fin d → ℂ) : X → Type _)).comp continuous_snd
  refine (FiberBundle.continuousAt_totalSpace (Fin d → ℂ) _).2 ⟨hbase.continuousAt, ?_⟩
  set e := extChartAt 𝓘(ℝ, Fin d → ℂ) p
  have hp : p ∈ e.source := mem_extChartAt_source p
  have hy : e p ∈ chartMapDomain (E := Fin d → ℂ) (Ψ τ) p (Ψ τ p) := by
    refine ⟨e.map_source hp, ?_⟩
    show Ψ τ (e.symm (e p)) ∈ (chartAt (Fin d → ℂ) (Ψ τ p)).source
    rw [e.left_inv hp]
    exact mem_chart_source _ _
  have h2 : ContinuousAt (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X => (a.1, e a.2.1))
      (τ, ⟨p, v⟩) := continuousAt_fst.prodMk
    ((continuousAt_extChartAt p).comp (f := fun a : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X => a.2.1)
      (x := (τ, ⟨p, v⟩)) hproj.continuousAt)
  have h3 := (contDiffAt_fderiv_isotopy hΨ hy).continuousAt.tendsto.comp h2.tendsto
  have h4 : Tendsto (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
      (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) p a.2).2) (𝓝 (τ, ⟨p, v⟩))
      (𝓝 (trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) p ⟨p, v⟩).2) :=
    ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) p).continuousAt
      (FiberBundle.mem_trivializationAt_proj_source (x := (⟨p, v⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)))).snd.tendsto.comp (continuous_snd.tendsto _)
  have h3' : ContinuousAt (fun a : ℝ × TangentBundle 𝓘(ℝ, Fin d → ℂ) X =>
      fderiv ℝ (chartMap (E := Fin d → ℂ) (Ψ a.1) p (Ψ τ p)) (e a.2.1)) (τ, ⟨p, v⟩) := h3
  refine (h3'.clm_apply h4).congr ?_
  filter_upwards [hproj.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) p).mem_nhds hp),
    hbase.continuousAt.preimage_mem_nhds
      ((isOpen_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (Ψ τ p)).mem_nhds
        (mem_extChartAt_source (I := 𝓘(ℝ, Fin d → ℂ)) (Ψ τ p)))] with a ha ha'
  refine Eq.trans ?_ (trivializationAt_snd_eq ha' _).symm
  refine Eq.trans ?_ (fderiv_chartMap_extChartAt (Ψ a.1).contMDiff ha ha' a.2.2)
  exact congrArg _ (trivializationAt_snd_eq ha a.2.2)

end Charts

end FurtherNotions.SignedEdges

end
