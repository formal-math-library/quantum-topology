/-
Functions of class L²_1 on a punctured surface.
-/
import Canon.Lemmas.FloerApplications.Taubes.SurfaceOperator
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.GlobalFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Operator

/-!
# Functions of class `L²_1` on a punctured surface

A nowhere zero vector field `X` on a punctured Riemann surface gives a metric, for which `X` and
`iX` are orthonormal.  If `X` is a unit field along the ends, these are cylinders.  The operators
`f ↦ df(X) + i df(iX) + T f` act from the functions of class `L²_1` to the square integrable ones.

## Main definitions

* `FarFloer.Taubes.surface v`: the punctured surface.
* `FarFloer.Taubes.surfaceMetric hX`: its metric.
* `FarFloer.Taubes.SquareField hX`, `FarFloer.Taubes.SobolevField hX`: the two spaces of functions.
* `FarFloer.Taubes.surfaceMap hX hT`: the operator.
-/

universe u

open Complex EmbeddedContact Filter Set Manifold MeasureTheory TopologicalSpace
open FurtherProofs.InstantonKnot
open scoped ContDiff Manifold Topology ENNReal

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} (v : Parametrisation M) [T1Space v.Domain]

/-- The punctured surface. -/
def surface : Opens v.Domain := ⟨v.interior, v.punctures.finite_toSet.isClosed.isOpen_compl⟩

instance : MeasurableSpace (surface v) := borel _

instance : BorelSpace (surface v) := ⟨rfl⟩

variable {v} [IsManifold 𝓘(ℂ) ω v.Domain] {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ}
  {X : v.Domain → ℂ}

/-- The vector fields `X` and `iX` on the punctured surface. -/
def surfaceFrame (X : v.Domain → ℂ) (i : Fin 2) (z : surface v) : TangentSpace 𝓘(ℝ, ℂ) z :=
  (show ℂ from ![1, I] i * X z)

variable (hX : IsSurfaceField v σ l X)

omit [T1Space v.Domain] in
private theorem exists_fderiv_eq {f : ℂ → ℂ} {x : ℂ} (h : DifferentiableAt ℂ f x) :
    ∃ D : ℂ →L[ℂ] ℂ, ∀ w, fderiv ℝ f x w = D w :=
  ⟨fderiv ℂ f x, fun _ => by rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; rfl⟩

omit [T1Space v.Domain] in
/-- Changes of charts have complex linear derivatives. -/
private theorem exists_tangentCoordChange_eq {z z₀ : v.Domain} (h : z ∈ (chartAt ℂ z₀).source) :
    ∃ D : ℂ →L[ℂ] ℂ, ∀ w, tangentCoordChange 𝓘(ℝ, ℂ) z z₀ z w = D w := by
  have h1 : DifferentiableAt ℂ (extChartAt 𝓘(ℂ) z₀ ∘ (extChartAt 𝓘(ℂ) z).symm)
      (extChartAt 𝓘(ℂ) z z) := by
    have h2 := contDiffWithinAt_ext_coord_change (I := 𝓘(ℂ)) (n := ω) z₀ z
      (y := extChartAt 𝓘(ℂ) z z) (by simp [h])
    exact (h2.differentiableWithinAt (by simp)).differentiableAt (by simp)
  obtain ⟨D, hD⟩ := exists_fderiv_eq h1
  refine ⟨D, fun w => ?_⟩
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact hD w

include hX in
theorem isLocalFrameOn_surfaceFrame :
    IsLocalFrameOn 𝓘(ℝ, ℂ) ℂ ∞ (surfaceFrame X) univ := by
  have h0 (z : surface v) : LinearIndependent ℝ fun i : Fin 2 => ![1, I] i * X z := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    rw [Fin.sum_univ_two] at hg
    have h1 : (g 0 + g 1 * I) * X z = 0 := by
      rw [← hg]
      simp
      ring
    have h2 := (mul_eq_zero.1 h1).resolve_right (hX.ne_zero z z.2)
    rw [Fin.forall_fin_two]
    simpa [Complex.ext_iff] using h2
  refine ⟨fun {z} _ => h0 z, fun {z} _ => ?_, fun i => contMDiffOn_univ.2 fun z => ?_⟩
  · exact ((h0 z).span_eq_top_of_card_eq_finrank' (by simp)).ge
  · rw [Bundle.contMDiffAt_section]
    have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun y : surface v => chartAt ℂ (z : v.Domain) y) z :=
      (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (z : v.Domain))
        (mem_chart_source ℂ _)).comp z (contMDiff_subtype_val z)
    have h1 : ContDiffAt ℝ ∞ (fun w => ![1, I] i * fieldInChart v X z w)
        (chartAt ℂ (z : v.Domain) z) := by
      refine contDiffAt_const.mul ((hX.contDiffOn z).contDiffAt ?_)
      refine ((chartAt ℂ (z : v.Domain)).isOpen_inter_preimage_symm (surface v).2).mem_nhds ⟨?_, ?_⟩
      · exact mem_chart_target ℂ _
      · rw [mem_preimage, (chartAt ℂ (z : v.Domain)).left_inv (mem_chart_source ℂ _)]
        exact z.2
    refine (h1.contMDiffAt.comp z hc).congr_of_eventuallyEq ?_
    have h2 : ∀ᶠ y : surface v in 𝓝 z, (y : v.Domain) ∈ (chartAt ℂ (z : v.Domain)).source :=
      continuousAt_subtype_val.eventually_mem (chart_source_mem_nhds ℂ (z : v.Domain))
    filter_upwards [h2] with y hy
    obtain ⟨D, hD⟩ := exists_tangentCoordChange_eq hy
    have h3 : fieldInChart v X z (chartAt ℂ (z : v.Domain) y) = D (X y) := by
      rw [fieldInChart, (chartAt ℂ (z : v.Domain)).left_inv hy]
      exact (DFunLike.congr_fun (mfderiv_chartAt_eq_tangentCoordChange (I := 𝓘(ℝ, ℂ)) hy) _).trans
        (hD _)
    have h4 : (trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) z ⟨y, surfaceFrame X i y⟩).2 =
        tangentCoordChange 𝓘(ℝ, ℂ) y z y (![1, I] i * X y) := rfl
    rw [h4, tangentCoordChange_opens, hD, Function.comp_apply, h3]
    exact D.map_smul _ _

/-- The metric for which `X` and `iX` are orthonormal. -/
def surfaceMetric : MetricFrame 𝓘(ℝ, ℂ) (surface v) 2 := .ofFrame (isLocalFrameOn_surfaceFrame hX)

/-- The square integrable functions on the punctured surface. -/
abbrev SquareField : Type := Lp ℂ 2 (surfaceMetric hX).volume

/-- The functions of class `L²_1` on the punctured surface. -/
abbrev SobolevField : Type := (MetricBundle.trivial (surfaceMetric hX) ℂ).jets

/-- The operator `f ↦ df(X) + i df(iX) + T f` on functions of class `L²_1`, for a bounded
potential `T`. -/
def surfaceMap {T : v.Domain → ℂ →L[ℝ] ℂ}
    (hT : MemLp (fun z : surface v => T z) ∞ (surfaceMetric hX).volume) :
    SobolevField hX →L[ℝ] SquareField hX :=
  (MetricBundle.trivial (surfaceMetric hX) ℂ).diracOperator ![.id ℝ ℂ, mulI]
    (fieldMulL _ (fun z : surface v => T z) hT)

end FarFloer.Taubes
