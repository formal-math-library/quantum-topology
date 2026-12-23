/-
Identifications of bundles of quaternion algebras as maps of bundles.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap

/-!
# Identifications as maps of bundles

An identification of two bundles of quaternion algebras is a map of bundles which changes neither
the frames nor the fibres nor the connections.  Maps of bundles depend only on the values of the
partial diffeomorphism on its source.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsIdentification.isBundleMap`: identifications.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.congr`: equal partial diffeomorphisms.
-/

open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j j' : OpenPartialHomeomorph N M}

/-- **Identifications** are maps of bundles. -/
theorem MetricBundle.IsIdentification.isBundleMap (h : F'.IsIdentification F.toMetricBundle j) :
    F'.IsBundleMap F j (fun _ => .refl ℝ ℍ[ℝ]) 1 0 where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  mfderiv_frame i hx := (h.mfderiv_frame i _ hx).trans (by simp [Matrix.one_apply])
  map_mul _ _ _ := rfl
  isCovered _ _ _ hx hk hl := h.contMDiffAt_transition hx hk hl
  re_eq_zero _ _ := rfl
  deriv_comp i hx hφ := (h.deriv_comp hx hφ i).trans (by
    simp [Matrix.one_apply, Ring.lie_def]
    rfl)

/-- Maps of bundles over the same partial diffeomorphism. -/
theorem QuaternionBundle.IsBundleMap.congr {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {B : N → Matrix (Fin n) (Fin n) ℝ} {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F'.IsBundleMap F j U B b) (hj : j' ≈ j) : F'.IsBundleMap F j' U B b := by
  have h1 {x : N} (hx : x ∈ j.source) : j' =ᶠ[𝓝 x] j := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy using hj.2 (hj.1 ▸ hy)
  have h2 {x : N} (hx : x ∈ j'.source) : x ∈ j.source := hj.1 ▸ hx
  have h3 := hj.symm'
  refine ⟨fun x hx =>
      ((h.contMDiffAt (h2 hx)).congr_of_eventuallyEq (h1 (h2 hx))).contMDiffWithinAt,
    (h.contMDiffOn_symm.mono h3.1.subset).congr h3.2, fun {x} i hx => ?_, h.map_mul,
    fun k l x hx hk hl => ?_, h.re_eq_zero, fun {x φ} i hx hφ => ?_⟩
  · rw [(h1 (h2 hx)).mfderiv_eq]
    exact (h.mfderiv_frame i (h2 hx)).trans
      (congrArg (fun y => (∑ l, B x i l • T.frame l y : E)) (h1 (h2 hx)).eq_of_nhds.symm)
  · refine (h.isCovered k l x (h2 hx) ((h1 (h2 hx)).eq_of_nhds ▸ hk) hl).congr_of_eventuallyEq ?_
    filter_upwards [h1 (h2 hx)] with y hy
    rw [MetricBundle.readMap, MetricBundle.readMap, hy]
  · have h4 := (h1 (h2 hx)).eq_of_nhds
    rw [h4] at hφ ⊢
    exact (MetricBundle.deriv_congr_of_eventuallyEq ((h1 (h2 hx)).mono fun y hy =>
      congrArg (fun z => (U y).symm (φ z)) hy) i).trans (h.deriv_comp i (h2 hx) hφ)

end FurtherProofs.InstantonKnot
