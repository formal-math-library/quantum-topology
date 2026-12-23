/-
Maps of bundles after a change of the frames or of the reference connection.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BySections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Recentre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Regauge

/-!
# Changes of a map of bundles

A map of bundles of quaternion algebras stays one if the frames of the second manifold, the
identifications of the fibres over it or the reference connection are changed.  If the frames, the
fibres and the connections correspond, then it is an identification.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.regauge`: other frames and fibres.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.recentre`: another connection.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.isIdentification`: identifications.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix MeasureTheory
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M}
  {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : N → Matrix (Fin n) (Fin n) ℝ}
  {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (h : IsBundleMap F' F j U B b)
include h

/-- A part of a map of bundles. -/
theorem restrOpen {s : Set N} (hs : IsOpen s) : F'.IsBundleMap F (j.restrOpen s hs) U B b where
  contMDiffOn := h.contMDiffOn.mono inter_subset_left
  contMDiffOn_symm := h.contMDiffOn_symm.mono inter_subset_left
  mfderiv_frame i hx := h.mfderiv_frame i hx.1
  map_mul := h.map_mul
  isCovered k l x hx := h.isCovered k l x hx.1
  re_eq_zero := h.re_eq_zero
  deriv_comp i hx := h.deriv_comp i hx.1

/-- **Other frames** of the second manifold and other identifications of the fibres over it. -/
theorem regauge {S : M → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, Measurable[borel M] fun x => S x i j) {R : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hR : ∀ k p, @Measurable M ℍ[ℝ] (borel M) (borel ℍ[ℝ]) fun y => F.turn k y ((R y).symm p))
    (hmul : ∀ x p q, R x (p * q) = R x p * R x q) :
    F'.IsBundleMap (F.regauge hS hm R hR hmul) j (fun x => (U x).trans (R (j x)))
      (fun x => B x * (S (j x))ᵀ) b where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  mfderiv_frame {x} i hx := by
    refine (h.mfderiv_frame i hx).trans ?_
    show _ = ∑ l, (B x * (S (j x))ᵀ) i l • ∑ m, S (j x) l m • T.frame m (j x)
    rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (hS _), mul_one]
  map_mul x p q := by simp [h.map_mul, hmul]
  isCovered k l x hx hk hl := by
    refine (h.isCovered k l x hx hk hl).congr_of_eventuallyEq (.of_forall fun y => ?_)
    refine ContinuousLinearMap.ext fun p => ?_
    exact congrArg (F.turn k (j y)) ((R (j y)).symm_apply_apply _)
  re_eq_zero := h.re_eq_zero
  deriv_comp {x φ} i hx hφ := by
    have h1 : F.IsDiffAt (fun y => (R y).symm (φ y)) (j x) := hφ
    have h2 (l : Fin n) : (F.regauge hS hm R hR hmul).deriv l φ (j x) =
        R (j x) (∑ m, S (j x) l m • F.deriv m (fun y => (R y).symm (φ y)) (j x)) := by
      refine Eq.trans ?_ (F.toMetricBundle.deriv_regauge hS hm R hR l _ (j x))
      simp only [LinearIsometryEquiv.apply_symm_apply]
      rfl
    refine (h.deriv_comp i hx h1).trans ?_
    simp only [h2, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, ← map_smul,
      ← map_sum, LinearIsometryEquiv.symm_apply_apply]
    rw [← sum_mul_smul, Matrix.mul_assoc, transpose_mul_of_mem (hS _), mul_one]

/-- **Another reference connection.** -/
theorem recentre [FiniteDimensional ℝ E] {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA : F.IsConnection A) :
    F'.IsBundleMap (F.recentre hA.1) j U B fun x => b x + formMap (B x) (U x).symm (A (j x)) where
  contMDiffOn := h.contMDiffOn
  contMDiffOn_symm := h.contMDiffOn_symm
  mfderiv_frame := h.mfderiv_frame
  map_mul := h.map_mul
  isCovered := h.isCovered
  re_eq_zero x i := by
    have h1 (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
      (U x).injective (by simp [h.map_mul])
    rw [PiLp.add_apply, formMap_apply_eq, Quaternion.re_add, h.re_eq_zero, zero_add,
      re_apply_of_map_mul h1]
    exact re_sum_eq_zero fun l => by simp [hA.2]
  deriv_comp {x φ} i hx hφ := by
    have h1 (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
      (U x).injective (by simp [h.map_mul])
    refine (h.deriv_comp i hx hφ).trans ?_
    simp only [deriv_recentre, smul_add, Finset.sum_add_distrib, map_add, PiLp.add_apply,
      formMap_apply_eq, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, map_sum, map_smul, map_sub,
      h1, smul_sub, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
    abel

/-- **Identifications** are the maps for which the frames, the fibres and the connections
correspond. -/
theorem isIdentification (hU : ∀ x ∈ j.source, U x = .refl ℝ ℍ[ℝ] ∧ B x = 1 ∧ b x = 0) :
    F'.IsIdentification F.toMetricBundle j := by
  refine MetricBundle.isIdentification_of_forall ⟨h.contMDiffOn, h.contMDiffOn_symm,
    fun i x hx => (h.mfderiv_frame i hx).trans (by simp [(hU x hx).2.1, Matrix.one_apply])⟩
    fun φ x hx hφ => ?_
  have h1 : (fun y => (U y).symm (φ (j y))) =ᶠ[𝓝 x] φ ∘ j := by
    filter_upwards [j.open_source.mem_nhds hx] with y hy
    rw [(hU y hy).1]
    rfl
  refine ⟨(h.isSmoothAt_comp hx hφ).congr_of_eventuallyEq h1.symm, fun i => ?_⟩
  refine (MetricBundle.deriv_congr_of_eventuallyEq h1.symm i).trans
    ((h.deriv_comp i hx hφ.isDiffAt).trans ?_)
  rw [Ring.lie_def, (hU x hx).2.1, (hU x hx).2.2, (hU x hx).1]
  simp only [PiLp.zero_apply, zero_mul, mul_zero, sub_zero, Matrix.one_apply, ite_smul, one_smul,
    zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

end FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap
