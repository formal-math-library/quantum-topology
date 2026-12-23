/-
Isomorphisms of bundles over orbifolds carry flat connections to flat connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FlatBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Density
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapFields
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Test

/-!
# Flat connections on isomorphic bundles over orbifolds

An isomorphism of bundles over two orbifolds carries flat connections and their parallel sections to
flat connections and parallel sections, for all metrics.  So if the flat connections of one bundle
have no parallel sections, then the same is true for the other bundle.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.eq_zero_of_covForm`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.InstantonKnot (formMap formMap_apply_eq re_apply_of_map_mul)

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {n : ℕ} {T : MetricFrame I X n}
  {T' : MetricFrame I' X' n} {F : QuaternionBundle T} {F' : QuaternionBundle T'}
  {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : X' → Matrix (Fin n) (Fin n) ℝ}
  {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : F'.IsBundleMap F j U B b)
  {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : X'} [I.Boundaryless] [I'.Boundaryless]
include h

/-- **Covariant derivatives** of sections which are carried over. -/
theorem covForm_comp (hx : x ∈ j.source) {φ : X → ℍ[ℝ]} (hφ : F.IsDiffAt φ (j x)) :
    F'.covForm (fun y => formMap (B y) (U y).symm (A (j y)) + b y) (fun y => (U y).symm (φ (j y)))
      x = formMap (B x) (U x).symm (F.covForm A φ (j x)) := by
  have hU (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
    (U x).injective (by simp [h.map_mul])
  ext i : 1
  simp only [covForm_apply, h.deriv_comp i hx hφ, formMap_apply_eq, PiLp.add_apply, Ring.lie_def,
    smul_add, smul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, map_add, map_sub, map_sum,
    map_smul, hU, add_mul, mul_add, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
  abel

/-- **Flat connections** are carried to flat connections. -/
theorem curvature_eq_zero (hx : x ∈ j.source) (hA : F.IsConnection A)
    (h0 : ∀ i m x, F.curvature A i m x = 0) (i m : Fin n) :
    F'.curvature (fun y => formMap (B y) (U y).symm (A (j y)) + b y) i m x = 0 := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  have h1 := h.isFibreMap_forms.eventuallyEq he.isFibreLift_forms (hA.1.isDiffAt (j x))
  refine (InstantonKnot.QuaternionBundle.curvature_congr (h1.add (h.shift_eventuallyEq he))
    i m).trans (he.isBundleMap.curvature_eq_zero he.lift_mem_source
      (isConnection_comp_proj_iff.2 hA) (.of_forall fun y i m =>
        (curvature_proj (hA.1.isDiffAt _) i m).trans (h0 i m _)) i m)

/-- **Flat connections without parallel sections.** -/
theorem eq_zero_of_covForm (hs : j.source = univ) (ht : j.target = univ)
    (h0 : ∀ a, F'.IsConnection a → (∀ i m x, F'.curvature a i m x = 0) → ∀ f, F'.IsSmooth f →
      (∀ x, (f x).re = 0) → F'.covForm a f = 0 → f = 0) (hA : F.IsConnection A)
    (hA0 : ∀ i m x, F.curvature A i m x = 0) {f : X → ℍ[ℝ]} (hf : F.IsSmooth f)
    (hr : ∀ x, (f x).re = 0) (hp : F.covForm A f = 0) : f = 0 := by
  have hx (x : X') : x ∈ j.source := hs ▸ mem_univ x
  have hU (x : X') (p : ℍ[ℝ]) : ((U x).symm p).re = p.re :=
    re_apply_of_map_mul (fun p q => (U x).injective (by simp [h.map_mul])) p
  have h1 : (fun y => (U y).symm (f (j y))) = 0 := h0 _ (h.isConnection hs hA)
    (fun i m x => h.curvature_eq_zero (hx x) hA hA0 i m) _
    (MetricBundle.isSmooth_iff.2 fun x => h.isSmoothAt_comp (hx x) (hf.isSmoothAt _))
    (fun x => (hU _ _).trans (hr _)) <| funext fun x => by
      rw [h.covForm_comp (hx x) (hf.isSmoothAt _).isDiffAt, hp, Pi.zero_apply, map_zero,
        Pi.zero_apply]
  funext y
  have h2 := congrFun h1 (j.symm y)
  rwa [j.right_inv (ht ▸ mem_univ y), Pi.zero_apply, map_eq_zero_iff _ (U _).symm.injective] at h2

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
