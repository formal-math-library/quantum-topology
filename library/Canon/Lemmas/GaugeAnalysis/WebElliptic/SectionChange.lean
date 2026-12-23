/-
Changes of coordinates between local sections of the charts of a bifold without singular set.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.Sections
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PartialDerivative
import Canon.Lemmas.GaugeAnalysis.BifoldSigns

/-!
# Changes of coordinates between chart sections

Composing a chart with a section of another chart gives a change of charts in the sense of the
atlas, and the Jacobians of these changes satisfy the cocycle law.

## Main definitions

* `GaugeAnalysis.chartChange`: a chart followed by a section.
* `GaugeAnalysis.sectionJacobian`: the Jacobian of the change between two sections.

## Main results

* `GaugeAnalysis.isLift_chartChange`: the change is a change of charts.
* `GaugeAnalysis.jacobian_chartChange_comp`: the chain rule for changes of charts.
-/

open Filter Set InstantonWeb GaugeAnalysis.Marking
open scoped Manifold ContDiff Topology

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {A : BifoldAtlas n I M (∅ : Set M)}

/-- The chart with index `i` followed by the section `σ`. -/
def chartChange (σ : ChartSection A) (i : A.Index) (r : Coord n) : Coord n :=
  σ.toFun (A.chart i r)

/-- The part of the chart with index `i` over the set of the section `σ`. -/
def changeDomain (σ : ChartSection A) (i : A.Index) : Set (Coord n) :=
  A.domain i ∩ A.chart i ⁻¹' σ.baseSet

/-- The part of a chart over the set of a section is open. -/
theorem isOpen_changeDomain (σ : ChartSection A) (i : A.Index) : IsOpen (changeDomain σ i) :=
  (A.continuousOn_chart i).isOpen_inter_preimage (A.isOpen_domain i) σ.isOpen_baseSet

/-- A chart followed by a section is smooth. -/
theorem contDiffOn_chartChange (σ : ChartSection A) (i : A.Index) :
    ContDiffOn ℝ ∞ (chartChange σ i) (changeDomain σ i) := fun r hr =>
  ((σ.contMDiffOn_toFun.contMDiffAt (σ.isOpen_baseSet.mem_nhds hr.2)).comp r
    (A.contMDiffAt_chart i r hr.1 (isFree_of_mem_domain hr.1))).contDiffAt.contDiffWithinAt

/-- A chart followed by a section is a change of charts. -/
theorem isLift_chartChange (σ : ChartSection A) (i : A.Index) :
    A.IsLift i σ.index (changeDomain σ i) (chartChange σ i) :=
  ⟨isOpen_changeDomain σ i, inter_subset_left, fun _ hr => σ.mapsTo hr.2,
    contDiffOn_chartChange σ i, fun _ hr => σ.chart_toFun _ hr.2⟩

/-- A point of a section over the set of another lies in the domain of the change. -/
theorem toFun_mem_changeDomain {σ ρ : ChartSection A} {p : M} (hσ : p ∈ σ.baseSet)
    (hρ : p ∈ ρ.baseSet) : σ.toFun p ∈ changeDomain ρ σ.index :=
  ⟨σ.mapsTo hσ, show A.chart σ.index (σ.toFun p) ∈ ρ.baseSet by rwa [σ.chart_toFun p hσ]⟩

/-- The change of charts to a further section factors through every change of charts. -/
theorem jacobian_chartChange_comp (σ : ChartSection A) {i j : A.Index} {U : Set (Coord n)}
    {ψ : Coord n → Coord n} (hl : A.IsLift i j U ψ) {r : Coord n} (hr : r ∈ U)
    (hσ : A.chart i r ∈ σ.baseSet) :
    jacobian (chartChange σ j) (ψ r) * jacobian ψ r = jacobian (chartChange σ i) r := by
  have hj : ψ r ∈ changeDomain σ j :=
    ⟨hl.2.2.1 hr, show A.chart j (ψ r) ∈ σ.baseSet by rwa [hl.2.2.2.2 r hr]⟩
  rw [← jacobian_comp (((contDiffOn_chartChange σ j).contDiffAt
      ((isOpen_changeDomain σ j).mem_nhds hj)).differentiableAt (by simp))
      ((hl.2.2.2.1.contDiffAt (hl.1.mem_nhds hr)).differentiableAt (by simp))]
  have he : chartChange σ j ∘ ψ =ᶠ[𝓝 r] chartChange σ i :=
    eventually_of_mem (hl.1.mem_nhds hr) fun y hy => by
      simp [chartChange, hl.2.2.2.2 y hy]
  ext α μ
  simp only [jacobian, he.fderiv_eq]

/-- The Jacobian of the change from the section `ρ` to the section `σ`. -/
def sectionJacobian (σ ρ : ChartSection A) (p : M) : Matrix (Fin n) (Fin n) ℝ :=
  jacobian (chartChange σ ρ.index) (ρ.toFun p)

/-- The cocycle law of the Jacobians. -/
theorem sectionJacobian_mul {σ ρ θ : ChartSection A} {p : M} (hσ : p ∈ σ.baseSet)
    (hρ : p ∈ ρ.baseSet) (hθ : p ∈ θ.baseSet) :
    sectionJacobian σ ρ p * sectionJacobian ρ θ p = sectionJacobian σ θ p := by
  have h := jacobian_chartChange_comp σ (isLift_chartChange ρ θ.index)
    (toFun_mem_changeDomain hθ hρ) (by rwa [θ.chart_toFun p hθ])
  simpa [sectionJacobian, chartChange, θ.chart_toFun p hθ] using h

section Inverse

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- Near a point of a section the chart followed by the section is the identity. -/
theorem chartChange_self {σ : ChartSection A} {p : M} (hσ : p ∈ σ.baseSet) :
    chartChange σ σ.index =ᶠ[𝓝 (σ.toFun p)] id := by
  obtain ⟨-, -, -, -, W, hW, hinj, -⟩ := exists_injOn_chartSection σ.index (σ.mapsTo hσ)
  have hm := (isOpen_changeDomain σ σ.index).mem_nhds (toFun_mem_changeDomain hσ hσ)
  have hc := ((contDiffOn_chartChange σ σ.index).continuousOn.continuousAt hm).preimage_mem_nhds
    (show W ∈ 𝓝 (chartChange σ σ.index (σ.toFun p)) by rwa [chartChange, σ.chart_toFun p hσ])
  filter_upwards [hm, hc, hW] with r hr hrW hr'
  exact hinj hrW hr' (σ.chart_toFun _ hr.2)

/-- A section has the identity for the Jacobian of its change to itself. -/
theorem sectionJacobian_self {σ : ChartSection A} {p : M} (hσ : p ∈ σ.baseSet) :
    sectionJacobian σ σ p = 1 := by
  rw [← jacobian_id (σ.toFun p)]
  ext α μ
  simp only [sectionJacobian, jacobian, (chartChange_self hσ).fderiv_eq]

end Inverse

/-- The Jacobian of a change between sections is smooth. -/
theorem contMDiffAt_sectionJacobian {σ ρ : ChartSection A} {p : M} (hσ : p ∈ σ.baseSet)
    (hρ : p ∈ ρ.baseSet) (α μ : Fin n) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun q => sectionJacobian σ ρ q α μ) p :=
  (contDiffAt_jacobian ((contDiffOn_chartChange σ ρ.index).contDiffAt
      ((isOpen_changeDomain σ ρ.index).mem_nhds (toFun_mem_changeDomain hρ hσ))) α μ).contMDiffAt.comp
    p (ρ.contMDiffOn_toFun.contMDiffAt (ρ.isOpen_baseSet.mem_nhds hρ))

end GaugeAnalysis

end
