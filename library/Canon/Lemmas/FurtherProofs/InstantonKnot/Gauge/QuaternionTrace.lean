/-
Traces of isometries of the quaternions.
-/
import Mathlib.Algebra.QuaternionBasis
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Quaternion

/-!
# Traces of isometries of the quaternions

The trace of an isometry of the quaternions tells how far it is from the identity.

## Main results

* `FurtherProofs.InstantonKnot.trace_eq_four_iff`: the identity.
* `FurtherProofs.InstantonKnot.norm_sub_star_sq`: conjugation with a unit quaternion.
-/

open scoped Quaternion RealInnerProductSpace

namespace FurtherProofs.InstantonKnot

/-- An isometry of the quaternions is the identity if and only if its trace is four. -/
theorem trace_eq_four_iff {L : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} :
    LinearMap.trace ℝ ℍ[ℝ] L.toLinearEquiv = 4 ↔ L = .refl ℝ ℍ[ℝ] := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · let b := stdOrthonormalBasis ℝ ℍ[ℝ]
    have h1 : ∑ i, ‖L (b i) - b i‖ ^ 2 = 0 := by
      have h2 := LinearMap.trace_eq_sum_inner (L.toLinearEquiv : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) b
      have h3 (i) : ‖L (b i) - b i‖ ^ 2 = 2 - 2 * ⟪b i, L (b i)⟫ := by
        rw [norm_sub_sq_real, L.norm_map, b.norm_eq_one, real_inner_comm]
        ring
      rw [h] at h2
      rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_sub_distrib, ← Finset.mul_sum]
      refine (congrArg (_ - 2 * ·) h2.symm).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Quaternion.finrank_eq_four]
      norm_num
    refine LinearIsometryEquiv.toLinearEquiv_injective (b.toBasis.ext' fun i => ?_)
    have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h1 i
      (Finset.mem_univ i)
    simpa [sub_eq_zero] using h4
  · subst h
    refine (LinearMap.trace_id ℝ ℍ[ℝ]).trans ?_
    rw [Quaternion.finrank_eq_four]
    norm_num

/-- **The trace of the conjugation** with a unit quaternion `w` is four if `w` is real. -/
theorem norm_sub_star_sq {w : ℍ[ℝ]} (hw : ‖w‖ = 1) {L : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]}
    (hL : ∀ q, L q = w * q * w⁻¹) : ‖w - star w‖ ^ 2 = 4 - LinearMap.trace ℝ ℍ[ℝ] L := by
  have h0 : w⁻¹ = star w := inv_eq_of_mul_eq_one_right (by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hw, mul_one,
      Quaternion.coe_one])
  have h1 : w.re ^ 2 + w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2 = 1 := by
    rw [← Quaternion.normSq_def', Quaternion.normSq_eq_norm_mul_self, hw, one_mul]
  obtain ⟨i, hi⟩ : ∃ i : ℍ[ℝ], i = ⟨0, 1, 0, 0⟩ := ⟨_, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℍ[ℝ], j = ⟨0, 0, 1, 0⟩ := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℍ[ℝ], k = ⟨0, 0, 0, 1⟩ := ⟨_, rfl⟩
  have h2 : LinearMap.trace ℝ ℍ[ℝ] L = (L 1).re + (L i).imI + (L j).imJ + (L k).imK := by
    refine (LinearMap.trace_eq_matrix_trace ℝ (QuaternionAlgebra.basisOneIJK (-1 : ℝ) 0 (-1))
      L).trans ?_
    rw [Matrix.trace, Fin.sum_univ_four, hi, hj, hk]
    simp [QuaternionAlgebra.basisOneIJK]
    rfl
  have hi' : i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 := by simp [hi]
  have hj' : j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 := by simp [hj]
  have hk' : k.re = 0 ∧ k.imI = 0 ∧ k.imJ = 0 ∧ k.imK = 1 := by simp [hk]
  rw [h2, hL, hL, hL, hL, h0, ← real_inner_self_eq_norm_sq, Quaternion.inner_def]
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, star_sub,
    star_star, mul_one, hi', hj', hk']
  linear_combination 4 * h1

end FurtherProofs.InstantonKnot
