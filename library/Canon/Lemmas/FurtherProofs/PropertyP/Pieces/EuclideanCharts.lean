/-
Charts with values in Euclidean space.
-/
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Charts with values in Euclidean space

A smooth manifold without boundary whose charts take values in some model space, such as the product
of a circle and a surface, is diffeomorphic to a manifold with charts in a Euclidean space.

## Main definitions

* `FurtherProofs.PropertyP.vectorCharts I M`: the charts with values in the vector space.

## Main results

* `FurtherProofs.PropertyP.exists_diffeomorph_euclidean`.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

noncomputable section

namespace FurtherProofs.PropertyP

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

section Charts

variable (I : ModelWithCorners ℝ E H) [I.Boundaryless] (M : Type u) [TopologicalSpace M]
  [ChartedSpace H M]

/-- The charts of a manifold without boundary, with values in the vector space of its model. -/
@[instance_reducible]
def vectorCharts : ChartedSpace E M :=
  let h : OpenPartialHomeomorph H E := I.toHomeomorph.toOpenPartialHomeomorph
  { atlas := (fun φ : OpenPartialHomeomorph M H => φ.trans h) '' atlas H M
    chartAt := fun x => (chartAt H x).trans h
    mem_chart_source := fun x => by simp [h]
    chart_mem_atlas := fun x => ⟨_, chart_mem_atlas H x, rfl⟩ }

variable [IsManifold I ∞ M]

theorem isManifold_vectorCharts :
    let _ := vectorCharts I M
    IsManifold 𝓘(ℝ, E) ∞ M := by
  let _ := vectorCharts I M
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨φ, hφ, rfl⟩ ⟨ψ, hψ, rfl⟩
  have key := (contDiffGroupoid ∞ I).compatible hφ hψ
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at key
  exact key.1.mono fun x hx => by simpa [I.range_eq_univ] using hx

/-- The change of the charts is a diffeomorphism. -/
def vectorChartsDiffeomorph :
    let _ := vectorCharts I M
    M ≃ₘ^∞⟮I, 𝓘(ℝ, E)⟯ M :=
  let _ := vectorCharts I M
  have : IsManifold 𝓘(ℝ, E) ∞ M := isManifold_vectorCharts I M
  { Equiv.refl M with
    contMDiff_toFun := fun x => by
      have h₁ := (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := ∞) x).contMDiffAt
        (extChartAt_target_mem_nhds x)
      refine (h₁.comp x (contMDiffAt_extChartAt (I := I) (x := x))).congr_of_eventuallyEq ?_
      filter_upwards [extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) x] with y hy
      exact ((extChartAt 𝓘(ℝ, E) x).left_inv hy).symm
    contMDiff_invFun := fun x => by
      have h₁ := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt
        (extChartAt_target_mem_nhds x)
      refine (h₁.comp x (contMDiffAt_extChartAt (I := 𝓘(ℝ, E)) (x := x))).congr_of_eventuallyEq ?_
      filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
      exact ((extChartAt I x).left_inv hy).symm }

end Charts

/-- A manifold of dimension `n` without boundary has charts with values in `EuclideanSpace`. -/
theorem exists_diffeomorph_euclidean [FiniteDimensional ℝ E] (I : ModelWithCorners ℝ E H)
    [I.Boundaryless] (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {n : ℕ} (hn : finrank ℝ E = n) :
    ∃ (M' : Type u) (_ : TopologicalSpace M') (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M')
      (_ : IsManifold (𝓡 n) ∞ M'), Nonempty (M ≃ₘ^∞⟮I, 𝓡 n⟯ M') := by
  have e : E ≃L[ℝ] EuclideanSpace ℝ (Fin n) := ContinuousLinearEquiv.ofFinrankEq (by simp [hn])
  have : (I.transContinuousLinearEquiv e).Boundaryless := ⟨by
    rw [I.transContinuousLinearEquiv_range, I.range_eq_univ, image_univ, e.surjective.range_eq]⟩
  let _ := vectorCharts (I.transContinuousLinearEquiv e) M
  exact ⟨M, _, _, isManifold_vectorCharts (I.transContinuousLinearEquiv e) M,
    ⟨(e.toTransContinuousLinearEquiv I M).trans (vectorChartsDiffeomorph _ M)⟩⟩

end FurtherProofs.PropertyP
