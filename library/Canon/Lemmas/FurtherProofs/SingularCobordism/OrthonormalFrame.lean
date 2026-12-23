/-
Orthonormal frames of metrics with cone angle `π` along surfaces in `ℝ × S³`.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeMetric
import Canon.Lemmas.FurtherProofs.SingularCobordism.OrthonormalOver

/-!
# Orthonormal frames of metrics with cone angle `π`

A metric with cone angle `π` along a surface in `ℝ × S³` is the metric of an orbifold.

## Main result

* `FurtherProofs.Orbifold.IsStructureOf.exists_isOrthonormalOver`: its orthonormal frames.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold SingularInstanton
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace ConeManifold

/-- **The orthonormal frames** of a metric with cone angle `π` along a surface in the product of the
line and the 3-sphere. -/
theorem IsStructureOf.exists_isOrthonormalOver {S : Set (ℝ × ℍ[ℝ])} {G : Gram4}
    {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hD : IsStructureOf D S G) (hG : ∀ t x, ‖x‖ = 1 → (t, x) ∉ S → (G t x).IsSymm) :
    ∃ T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold D) 4,
      T.IsPositiveOver sphereFrame.cylinder ∧
        T.IsOrthonormalOver sphereFrame.cylinder (fun p => G p.1 (toQuaternion p.2)) (fun p => p)
          {p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 | (p.1, toQuaternion p.2) ∉ S} := by
  obtain ⟨T, hT⟩ := exists_det_pos (D := D) sphereFrame.cylinder
  obtain ⟨g, hg⟩ := hD.exists_isFormAt T
  obtain ⟨T', hT', h1⟩ := exists_isOrthonormal hT (fun y => (hg y).1.symm) (fun y => (hg y).2)
    (fun k i j y hy => ((hg y).1.contMDiffAt ((T.isLocalFrameOn_gauge k).contMDiffAt
      (T.isOpen_source k) hy) i j).contMDiffWithinAt) fun m _ hm =>
        apply_move T (fun y => (hg y).1) hm
  refine ⟨T', hT', fun y hy hyS => ?_⟩
  set B := T'.cover.derivMatrix sphereFrame.cylinder (toManifold (D := D)) y
  set P := G (toManifold y).1 (toQuaternion (toManifold y).2)
  have hP : (B * P * Bᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      show Pᵀ = P from hG _ _ (norm_toQuaternion_coe _) hyS, Matrix.mul_assoc]
  refine Matrix.toBilin'.injective (LinearMap.BilinForm.ext_of_isSymm
    (Matrix.isSymm_toBilin'_iff_isSymm.2 hP)
    (Matrix.isSymm_toBilin'_iff_isSymm.2 Matrix.isSymm_one) fun c => ?_)
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.one_mulVec]
  have h2 : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) toManifold y
      (∑ μ, c μ • T'.cover.frame μ y) =
        ∑ ν, Matrix.vecMul c B ν • sphereFrame.cylinder.frame ν (toManifold y) := by
    rw [map_sum]
    simp only [map_smul, InstantonKnot.MetricFrame.mfderiv_frame_eq_sum T'.cover
      sphereFrame.cylinder, Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  have h3 : g y (∑ μ, c μ • T'.cover.frame μ y) (∑ μ, c μ • T'.cover.frame μ y) = c ⬝ᵥ c := by
    simp [h1 y _ _, Matrix.one_apply, dotProduct]
  refine Eq.trans ?_ (((hg y).1.eq _ hy).symm.trans h3)
  refine Eq.trans ?_ (congrArg (frameLength G (toManifold y)) h2).symm
  rw [frameLength_sum_frame, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rfl

end FurtherProofs.Orbifold
