/-
Weak gauge transformations on isomorphic bundles over a Riemannian orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Metrics
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.WeakGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.FibreMap

/-!
# Weak gauge transformations on isomorphic bundles

Let two bundles of quaternion algebras over an orbifold be isomorphic such that their connections
agree, over an isometry of two Riemannian metrics which is the identity.  The sections of local
class `L²_1` and the weak gauge transformations correspond.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isLocalJet`: sections.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isWeakGauge`,
  `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.of_isWeakGauge`: weak gauge
  transformations.
-/

open scoped Manifold ENNReal NNReal Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.InstantonKnot (convergesInMean_piLp convergesInMean_top_bilin formMap
  formMap_apply formMap_formMap formMap_one_id norm_formMap_le)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T T' : MetricFrame I M n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : M → Matrix (Fin n) (Fin n) ℝ}
  (h : F'.IsBundleMap F (.refl M) U B 0) (hT : T'.IsIsometry T (.refl M))
  {a a' g : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f u : M → ℍ[ℝ]}
include h hT

/-- **Sections of local class `L²_1`** correspond. -/
theorem isLocalJet (hf : F.IsLocalJet f g) : F'.IsLocalJet (fun x => (U x).symm (f x)) fun x =>
    formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (g x) := by
  obtain ⟨w, hw, h1, h2⟩ := hf
  have hp := hT.measurePreserving rfl rfl
  have hv : T'.volume = T.volume := Measure.map_id.symm.trans hp.map_eq
  have hU := h.isFibreMap.aestronglyMeasurable rfl hp.quasiMeasurePreserving
  have hB := h.isFibreMap_forms.aestronglyMeasurable rfl hp.quasiMeasurePreserving
  have hU1 (x : M) : ‖((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by simp
  have hB1 (x : M) := norm_formMap_le zero_le_one (fun i j => entry_norm_bound_of_unitary
    (Matrix.mem_specialOrthogonalGroup_iff.1 (h.mem_specialOrthogonalGroup hT (mem_univ x))).1 i j)
      (hU1 x)
  rw [hv] at hU hB
  refine ⟨fun k x => (U x).symm (w k x), fun k => MetricBundle.isSmooth_iff.2 fun x =>
    h.isSmoothAt_comp (mem_univ x) ((hw k).isSmoothAt x), fun K hK => ?_, fun i K hK => ?_⟩
  · rw [hv]
    exact convergesInMean_top_bilin (ContinuousLinearMap.id ℝ _)
      (memLp_top_of_bound hU.restrict 1 (ae_of_all _ hU1)) (h1 K hK)
  · rw [hv]
    refine ((convergesInMean_top_bilin (ContinuousLinearMap.id ℝ _)
      (memLp_top_of_bound hB.restrict _ (ae_of_all _ hB1)) (convergesInMean_piLp (a := fun k =>
        F.gradient (w k)) fun i => h2 i K hK)).clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ])
          i)).congr (fun k => ae_of_all _ fun x => ?_) (ae_eq_refl _)
    refine (formMap_apply _ _ _ i).trans (Eq.trans ?_ ((h.deriv_comp i (mem_univ x)
      ((hw k).isDiffAt _)).trans (sub_eq_self.2 (by simp [Ring.lie_def]))).symm)
    rw [map_sum]
    exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).symm

/-- **Weak gauge transformations** correspond. -/
theorem isWeakGauge (hu : F.IsWeakGauge a a' u) :
    F'.IsWeakGauge (fun x => formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x))
      (fun x => formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a' x)) fun x => (U x).symm (u x) := by
  refine ⟨fun x => by rw [LinearIsometryEquiv.norm_map, hu.norm_eq_one], ?_⟩
  refine (h.isLocalJet hT hu.isLocalJet).congr (ae_eq_refl _) (ae_of_all _ fun x => ?_)
  have hm (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
    (U x).injective (by simp [h.map_mul])
  ext i : 1
  simp [formMap_apply, hm, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]

theorem of_isWeakGauge (hu : F'.IsWeakGauge
    (fun x => formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x))
      (fun x => formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a' x)) u) :
    F.IsWeakGauge a a' fun x => U x (u x) := by
  have h1 : F.IsBundleMap F' (.refl M) (fun x => (U x).symm) (fun x => (B x)⁻¹) 0 :=
    (congrArg (F.IsBundleMap F' _ _ _) (funext fun x => by simp)).mp (h.symm hT.isPositive)
  have h2 (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : M) : formMap (B x)⁻¹ (U x : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a x)) = a x := by
    rw [formMap_formMap, Matrix.nonsing_inv_mul _ (h.det_pos hT.isPositive (mem_univ x)).ne'.isUnit]
    simp
  have h3 := h1.isWeakGauge (MetricFrame.IsIsometry.symm hT) hu
  simp only [LinearIsometryEquiv.symm_symm, h2] at h3
  exact h3

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
