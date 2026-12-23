/-
Connections over orbifolds which correspond under a map of bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Connection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# Connections and maps of bundles over orbifolds

A map of bundles over a homeomorphism of orbifolds carries the connections on the second bundle to
those on the first one, also up to gauge transformations.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isConnection_iff`: connections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isGaugeEquivalent_iff`: gauge equivalence.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.InstantonKnot (formMap formMap_formMap formMap_apply_eq re_apply_of_map_mul)

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin n) (Fin n) ℝ}
  {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F'.IsBundleMap F j U B b)
  {A A' : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} [I'.Boundaryless]
include h

/-- The way back. -/
private theorem symm_apply (hj : T'.IsPositive T j) (ht : j.target = univ) : (fun y =>
    formMap (B (j.symm y))⁻¹ (U (j.symm y)).symm.symm
      (formMap (B (j.symm y)) (U (j.symm y)).symm (A (j (j.symm y))) + b (j.symm y)) +
        -formMap (B (j.symm y))⁻¹ (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (b (j.symm y))) = A := by
  funext y
  have hy : y ∈ j.target := ht ▸ mem_univ y
  have h1 := (h.det_pos hj (j.map_target hy)).ne'.isUnit
  rw [map_add, LinearIsometryEquiv.symm_symm, add_neg_cancel_right, formMap_formMap,
    Matrix.nonsing_inv_mul _ h1, j.right_inv hy]
  simp

variable [I.Boundaryless]

/-- Connections are carried to connections. -/
theorem isConnection (hs : j.source = univ) (hA : F.IsConnection A) :
    F'.IsConnection fun y => formMap (B y) (U y).symm (A (j y)) + b y := by
  have hx (x : X') : x ∈ j.source := hs ▸ mem_univ x
  refine ⟨MetricBundle.isSmooth_iff.2 fun x =>
    (h.isSmoothAt_form (hx x) (hA.1.isSmoothAt _)).add (h.isSmoothAt_shift (hx x)), fun x i => ?_⟩
  rw [PiLp.add_apply, formMap_apply_eq, Quaternion.re_add, h.re_eq_zero, add_zero,
    re_apply_of_map_mul fun p q => (U x).injective (by simp [h.map_mul])]
  exact InstantonKnot.QuaternionBundle.re_sum_eq_zero fun l => by simp [hA.2]

/-- Gauge equivalent connections are carried to such connections. -/
theorem isGaugeEquivalent (hs : j.source = univ) (hA : F.IsGaugeEquivalent A A') :
    F'.IsGaugeEquivalent (fun y => formMap (B y) (U y).symm (A (j y)) + b y)
      fun y => formMap (B y) (U y).symm (A' (j y)) + b y := by
  have hx (x : X') : x ∈ j.source := hs ▸ mem_univ x
  obtain ⟨u, hu, rfl⟩ := hA
  exact ⟨fun y => (U y).symm (u (j y)), ⟨MetricBundle.isSmooth_iff.2 fun x =>
    h.isSmoothAt_comp (hx x) (hu.1.isSmoothAt _), fun x => by simp [hu.2]⟩, funext fun x =>
      h.gaugeTransform_eq (hx x) (hu.1.isDiffAt _) (ne_zero_of_mem_gaugeGroup hu _)⟩

variable (hj : T'.IsPositive T j) (hs : j.source = univ) (ht : j.target = univ)
include hj hs ht

/-- **Connections correspond.** -/
theorem isConnection_iff : (F'.IsConnection fun y => formMap (B y) (U y).symm (A (j y)) + b y) ↔
    F.IsConnection A := by
  refine ⟨fun hA => ?_, h.isConnection hs⟩
  have h1 := (h.symm hj).isConnection ht hA
  rwa [h.symm_apply hj ht] at h1

/-- **Gauge equivalent connections correspond.** -/
theorem isGaugeEquivalent_iff :
    F'.IsGaugeEquivalent (fun y => formMap (B y) (U y).symm (A (j y)) + b y)
      (fun y => formMap (B y) (U y).symm (A' (j y)) + b y) ↔ F.IsGaugeEquivalent A A' := by
  refine ⟨fun hA => ?_, h.isGaugeEquivalent hs⟩
  have h1 := (h.symm hj).isGaugeEquivalent ht hA
  rwa [h.symm_apply hj ht, h.symm_apply hj ht] at h1

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
