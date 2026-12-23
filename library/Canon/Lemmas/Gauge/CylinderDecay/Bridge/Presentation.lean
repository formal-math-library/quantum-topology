/-
The coordinate model of a bundle over a Riemannian three-manifold.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Bundle
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Metric

/-!
# The coordinate model of a bundle over a Riemannian manifold

Finitely many positively oriented coordinate systems, the weights of the metric in them and the
conjugations by the transition functions of the bundle form a coordinate model.

## Main results

* `Gauge.CylinderDecay.Charts.exists_isPresentation`: the model exists.
-/

open scoped Manifold ContDiff Topology
open Filter Set Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe u w

namespace Gauge.CylinderDecay

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {G : Submonoid 𝔸}
  {P : MatrixBundle.{w} (𝓡 3) M G} {o : Manifold.Orientation (𝓡 3) M} {ι : Type} [Fintype ι]

/-- **The coordinate model.**  Coordinate systems of a compact manifold, a metric and a bundle
with a Lie frame give a coordinate model with the weights of the metric. -/
theorem Charts.exists_isPresentation [CompactSpace M] [T2Space M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x))
    (C : Charts o P.baseSet ι) (L : LieFrame G) :
    ∃ Y : Model ι, IsPresentation Y C L ∧ ∀ γ, Y.N γ = coordWeight g (C.ψ γ) :=
  ⟨{  Q := fun γ => (C.ψ γ).target
      O := fun γ δ => chartOverlap (C.ψ γ) (C.ψ δ)
      τ := fun γ δ => chartChange (C.ψ γ) (C.ψ δ)
      lo := C.lo
      hi := C.hi
      lo' := C.lo'
      hi' := C.hi'
      φ := C.partition
      N := fun γ => coordWeight g (C.ψ γ)
      g := C.bundleRot L
      isOpen_Q := fun γ => (C.ψ γ).open_target
      isOpen_O := C.isOpen_chartOverlap
      O_subset := fun _ _ _ hx => hx.1
      O_self := C.chartOverlap_self
      τ_self := fun γ _ hx => C.chartChange_self γ hx
      τ_mem := C.mapsTo_chartChange
      τ_trans := fun γ δ ε _ hx hx' => C.chartChange_trans γ δ ε hx hx'
      τ_smooth := C.contDiffOn_chartChange
      det_pos := fun γ δ _ hx => C.det_jac_pos γ δ hx
      lo'_lt := C.lo'_lt
      lo_lt_hi := C.lo_lt_hi
      hi_lt := C.hi_lt
      outer_subset := C.outer_subset
      near := C.near
      φ_smooth := C.contDiff_partition
      φ_smoothOn := C.contDiffOn_partition
      φ_nonneg := C.partition_nonneg
      φ_support := C.tsupport_partition_subset
      φ_trans := fun γ δ ε _ hx => C.partition_trans γ δ ε hx
      φ_eq_zero := fun γ δ _ hx hx' => C.partition_eq_zero γ δ hx hx'
      φ_sum := fun γ _ hx => C.sum_partition γ hx
      N_smooth := fun γ => contDiffOn_coordWeight g (C.smooth γ)
      N_symm := fun γ => coordWeight_symm g (C.ψ γ)
      N_pos := fun γ _ hx => coordWeight_pos g (C.smooth γ) hx
      N_trans := fun γ δ _ hx =>
        coordWeight_change g (C.smooth γ) (C.smooth δ) hx.1 hx.2 (C.det_jac_pos γ δ hx)
      g_smooth := C.contDiffOn_bundleRot L
      g_isRot := fun γ δ _ hx => C.isRot_bundleRot L γ δ hx
      g_self := fun γ _ hx => C.bundleRot_self L γ hx
      g_trans := fun γ δ ε _ hx hx' => C.bundleRot_trans L γ δ ε hx hx' },
    ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, fun _ _ _ _ => rfl⟩, fun _ => rfl⟩

end Gauge.CylinderDecay

end
