/-
Maps of bundles over orbifolds carry contractions of curvatures with functions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Contraction

/-!
# Contractions over maps of orbifolds

An isomorphism of two bundles of quaternion algebras over an isometry of orbifolds carries the
contraction of a curvature with a function to such a contraction.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.frameDeriv_comp`: derivatives of functions.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.contraction_eq`: contractions.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {X' : Type*}
  [TopologicalSpace X'] [OrbifoldSpace I' X'] {j : OpenPartialHomeomorph X' X}
  {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : X'} {n : ℕ} {T : MetricFrame I X n} {T' : MetricFrame I' X' n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {B : X' → Matrix (Fin n) (Fin n) ℝ}
  {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (h : F'.IsBundleMap F j U B b) (hx : x ∈ j.source) {f : X → ℝ} (hf : IsDiffFunctionAt I f (j x))
include h hx hf

/-- **Derivatives of functions** along the frames correspond. -/
theorem frameDeriv_comp (i : Fin n) :
    T'.frameDeriv i (f ∘ j) x = ∑ l, B x i l * T.frameDeriv l f (j x) := by
  obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
  have h1 : IsDiffFunctionAt I' (f ∘ j) x := by
    have h2 : ContMDiffAt I 𝓘(ℝ) 1 (f ∘ proj) (e (lift x)) := he.apply_lift ▸ hf
    exact (h2.comp _ ((he.contMDiffAt he.lift_mem_source).of_le (by simp))).congr_of_eventuallyEq
      (he.comp_eventuallyEq f he.lift_mem_source)
  have h3 (y : X') : (U y).symm 1 = 1 := by
    have h4 : U y 1 * U y 1 = U y 1 := by rw [← h.map_mul, mul_one]
    have h5 : U y 1 ≠ 0 := fun h5 => one_ne_zero ((U y).map_eq_zero_iff.1 h5)
    rw [LinearIsometryEquiv.symm_apply_eq]
    exact (mul_left_cancel₀ h5 (h4.trans (mul_one _).symm)).symm
  have h6 := h.deriv_comp i hx (MetricBundle.IsDiffAt.smul hf (F.isSmooth_one.isDiffAt (j x)))
  have h7 := MetricBundle.deriv_smul (i := i) h1 (F'.isSmooth_one.isDiffAt x)
  simp only [map_smul, h3, MetricBundle.deriv_smul hf (F.isSmooth_one.isDiffAt (j x)), deriv_one,
    smul_zero, add_zero, map_sum, Ring.lie_def, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    sub_self, sub_zero] at h6
  refine smul_left_injective ℝ (one_ne_zero : (1 : ℍ[ℝ]) ≠ 0) ?_
  simp only [Finset.sum_smul, mul_smul]
  refine Eq.trans ?_ (h7.symm.trans h6)
  rw [deriv_one, smul_zero, add_zero]

/-- **Contractions of the curvature** with functions correspond. -/
theorem contraction_eq (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hA : F.forms.IsDiffAt A (j x)) :
    F'.contraction (f ∘ j) (fun y => formMap (B y) (U y).symm (A (j y)) + b y) x =
      formMap (B x) (U x).symm (F.contraction f A (j x)) := by
  have h1 (k l : Fin n) : ∑ i, B x i k * B x i l = if k = l then 1 else 0 := by
    have h := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hB x hx)).1
    exact (congrFun (congrFun h k) l).trans Matrix.one_apply
  refine PiLp.ext fun m => ?_
  set d : Fin n → ℝ := fun l => T.frameDeriv l f (j x)
  set K : Fin n → ℍ[ℝ] := fun k => ∑ p, B x m p • F.curvature A k p (j x)
  have h2 (i : Fin n) : F'.curvatureForm (fun y => formMap (B y) (U y).symm (A (j y)) + b y) x i m =
      (U x).symm (∑ k, B x i k • K k) := by
    refine (h.curvature_eq hB hx hA i m).trans (congrArg _ ?_)
    simp only [K, Finset.smul_sum, smul_smul]
  have h3 : formMap (B x) (U x).symm (F.contraction f A (j x)) m = (U x).symm (∑ k, d k • K k) := by
    rw [InstantonKnot.formMap_apply_eq]
    refine congrArg (U x).symm ?_
    simp only [contraction, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
      Finset.smul_sum, K, d]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ => smul_comm ..
  rw [h3, contraction, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, h2, h.frameDeriv_comp hx hf]
  have h4 (k : Fin n) : ∑ i, (∑ l, B x i l * d l) * B x i k = d k := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_right_comm _ (d _), ← Finset.sum_mul, h1, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [← map_smul, ← map_sum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact congrArg (U x).symm (Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_smul, h4])

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
