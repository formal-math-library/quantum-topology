/-
The orientation of a manifold with holomorphic charts.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Kaehler.Structure
import Canon.Manifold.Orientation
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# Manifolds with holomorphic charts are orientable

A linear automorphism that commutes with a complex structure has positive determinant, so the
constant orientation of the charts is an orientation of the manifold.

## Main results

* `FurtherNotions.WeightFiltration.CommutesWithCharts.nonempty_orientation`: the orientation exists.
-/

open Bundle Manifold Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.WeightFiltration

/-- An invertible linear map that commutes with a complex structure has positive determinant. -/
theorem det_pos_of_comm {V : Type*} [AddCommGroup V] [Module ℝ V] {J A : V →ₗ[ℝ] V}
    (hJ : ∀ v, J (J v) = -v) (hA : ∀ v, A (J v) = J (A v)) (h : A.det ≠ 0) : 0 < A.det := by
  let φ : ℂ →ₐ[ℝ] Module.End ℝ V := Complex.liftAux J (LinearMap.ext hJ)
  let _ : Module ℂ V := Module.compHom V φ.toRingHom
  have hφ : ∀ (z : ℂ) (v : V), z • v = z.re • v + z.im • J v := fun z v => by
    show φ z v = _
    rw [Complex.liftAux_apply]
    rfl
  have _ : IsScalarTower ℝ ℂ V := ⟨fun r z v => by
    rw [hφ, hφ]
    simp [smul_add, mul_smul]⟩
  have hz : ∀ (z : ℂ) (v : V), A (z • v) = z • A v := fun z v => by
    rw [hφ, hφ, map_add, map_smul, map_smul, hA]
  let A' : V →ₗ[ℂ] V := { A with map_smul' := hz }
  refine lt_of_le_of_ne ?_ h.symm
  rw [show A = A'.restrictScalars ℝ from rfl, LinearMap.det_restrictScalars,
    Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

variable {n : ℕ} {J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A manifold with holomorphic charts is orientable. -/
theorem CommutesWithCharts.nonempty_orientation (hM : CommutesWithCharts J M)
    (hJ : ∀ v, J (J v) = -v) : Nonempty (Manifold.Orientation (𝓡 n) M) := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
  refine ⟨⟨fun _ => b.orientation, fun x₀ => ?_⟩⟩
  filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 n) x₀] with x hx
  have hx' := mem_extChartAt_source (I := 𝓡 n) x
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearEquiv.ofLinearMap (tangentCoordChange (𝓡 n) x x₀ x).toLinearMap
      (tangentCoordChange (𝓡 n) x₀ x x).toLinearMap
      (LinearMap.ext fun v =>
        (tangentCoordChange_comp ⟨⟨hx, hx'⟩, hx⟩).trans (tangentCoordChange_self hx))
      (LinearMap.ext fun v =>
        (tangentCoordChange_comp ⟨⟨hx', hx⟩, hx'⟩).trans (tangentCoordChange_self hx'))
  refine ⟨L, fun v => rfl, ?_⟩
  refine (Basis.orientation_map b L).symm.trans ((b.orientation_eq_iff_det_pos _).2 ?_).symm
  rw [Module.Basis.coe_map, ← LinearEquiv.coe_coe, Module.Basis.det_comp, Module.Basis.det_self,
    mul_one]
  exact det_pos_of_comm (J := J.toLinearMap) hJ (fun v => hM x x₀ x hx' hx v)
    (LinearEquiv.isUnit_det' L).ne_zero

end FurtherNotions.WeightFiltration

end
