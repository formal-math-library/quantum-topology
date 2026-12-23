/-
Maps of bundles of quaternion algebras by their sections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections

/-!
# Maps of bundles by their sections

Automorphisms of the quaternions between the fibres over a partial diffeomorphism are a map of
bundles which keeps the connections if they carry smooth sections and their derivatives to each
other.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.isBundleMap_of_forall`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}

/-- **Maps which keep the connections** are those which carry smooth sections and their derivatives
to each other. -/
theorem isBundleMap_of_forall (hj : T'.IsPositive T j) {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ x p q, U x (p * q) = U x p * U x q) {B : N → Matrix (Fin n) (Fin n) ℝ}
    (hB : ∀ x ∈ j.source, ∀ i, mfderiv I' I j x (T'.frame i x) = ∑ l, B x i l • T.frame l (j x))
    (h : ∀ φ : M → ℍ[ℝ], ∀ x ∈ j.source, F.IsSmoothAt φ (j x) →
      F'.IsSmoothAt (fun y => (U y).symm (φ (j y))) x ∧
        ∀ i, F'.deriv i (fun y => (U y).symm (φ (j y))) x =
          (U x).symm (∑ l, B x i l • F.deriv l φ (j x))) : F'.IsBundleMap F j U B 0 := by
  obtain ⟨B', b, h1⟩ := exists_isBundleMap (F := F) (F' := F') hj hU
    (MetricBundle.isCovered_of_forall fun φ x hx hφ => (h φ x hx hφ).1)
  have hB' {x : N} (hx : x ∈ j.source) : B' x = B x :=
    T.eq_of_sum_smul_frame_eq fun i => (h1.mfderiv_frame i hx).symm.trans (hB x hx i)
  refine ⟨h1.contMDiffOn, h1.contMDiffOn_symm, fun i hx => hB _ hx i, hU, h1.isCovered,
    fun _ _ => rfl, fun {x φ} i hx hφ => ?_⟩
  have hb : b x i = 0 := by
    refine eq_zero_of_forall_lie (h1.re_eq_zero x i) fun c => ?_
    set k := T.index (j x)
    have hk : j x ∈ T.source k := T.mem_source_index _
    -- a smooth section with a given value
    let φ (y : M) : ℍ[ℝ] := (F.turn k y).symm (F.turn k (j x) (U x c))
    have hφ : F.IsSmoothAt φ (j x) := (MetricBundle.isSmoothAt_iff hk).2
      ((contMDiffAt_const (c := F.turn k (j x) (U x c))).congr_of_eventuallyEq
        (.of_forall fun y => (F.turn k y).apply_symm_apply _))
    have h2 := h1.deriv_comp i hx hφ.isDiffAt
    rw [(h φ x hx hφ).2 i, hB' hx, eq_comm, sub_eq_self] at h2
    simpa [φ] using h2
  rw [h1.deriv_comp i hx hφ, hB' hx, hb]
  rfl

end FurtherProofs.InstantonKnot.QuaternionBundle
