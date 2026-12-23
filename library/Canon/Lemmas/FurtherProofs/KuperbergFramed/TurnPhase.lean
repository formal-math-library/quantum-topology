/-
The rotation of a framing turned by quaternions.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.NormalTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TurnVector

/-!
# The combing of a turned framing

A framing is turned by a map to the unit quaternions. Then the projection of its first vector to a
surface is turned by the difference of the arguments of the two phases.

## Main results

* `turnVector_of_rotor`: a tangent vector of the surface, seen from the two combings.
-/

open Kuperberg Manifold3.KKT
open scoped Manifold ContDiff Quaternion ComplexConjugate

namespace FurtherProofs.KuperbergFramed

/-- The first coordinate of a vector turned backwards. -/
theorem rotor_star_apply_zero (q : ℍ[ℝ]) (v : VecThree) :
    rotor (star q) v 0 = rotor q (EuclideanSpace.single 0 1) 0 * v 0 +
      rotor q (EuclideanSpace.single 0 1) 1 * v 1 +
        rotor q (EuclideanSpace.single 0 1) 2 * v 2 := by
  simp [rotor_apply]
  ring

/-- The first coordinate of the cross product of two vectors turned backwards. -/
theorem rotor_star_cross {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) (v m : VecThree) :
    rotor (star q) v 1 * rotor (star q) m 2 - rotor (star q) v 2 * rotor (star q) m 1 =
      rotor q (EuclideanSpace.single 0 1) 0 * (v 1 * m 2 - v 2 * m 1) +
        rotor q (EuclideanSpace.single 0 1) 1 * (v 2 * m 0 - v 0 * m 2) +
        rotor q (EuclideanSpace.single 0 1) 2 * (v 0 * m 1 - v 1 * m 0) := by
  have key : rotor (star q) v 1 * rotor (star q) m 2 - rotor (star q) v 2 * rotor (star q) m 1 =
      Quaternion.normSq q * (rotor q (EuclideanSpace.single 0 1) 0 * (v 1 * m 2 - v 2 * m 1) +
        rotor q (EuclideanSpace.single 0 1) 1 * (v 2 * m 0 - v 0 * m 2) +
        rotor q (EuclideanSpace.single 0 1) 2 * (v 0 * m 1 - v 1 * m 0)) := by
    rw [Quaternion.normSq_def']
    simp [rotor_apply]
    ring
  rw [key, hq, one_mul]

/-- The projections of the first coordinate vector and of its image under a turn to the plane
orthogonal to a unit vector, seen from a vector of this plane. -/
theorem conj_phase_mul_phase_mul {m v : VecThree} (hm : m 0 ^ 2 + m 1 ^ 2 + m 2 ^ 2 = 1)
    (hv : v 0 * m 0 + v 1 * m 1 + v 2 * m 2 = 0) {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) :
    conj (phase q m) * phase q (-m) * ⟨v 0, v 1 * m 2 - v 2 * m 1⟩ =
      ((1 - m 0 ^ 2 : ℝ) : ℂ) * ⟨rotor (star q) v 0, rotor (star q) v 1 * rotor (star q) m 2 -
        rotor (star q) v 2 * rotor (star q) m 1⟩ := by
  have h1 : conj (phase q m) * phase q (-m) = conj (phase q m * conj (phase q (-m))) := by simp
  rw [h1, phase_mul_conj hm, rotor_star_apply_zero, rotor_star_cross hq]
  generalize rotor q (EuclideanSpace.single 0 1) = b
  have h2 : inner ℝ m b = m 0 * b 0 + m 1 * b 1 + m 2 * b 2 := by
    simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
  rw [h2]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination (b 1 * v 1 + b 2 * v 2) * hm - (b 1 * m 1 + b 2 * m 2) * hv
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination (b 1 * (v 2 * m 0 - v 0 * m 2) + b 2 * (v 0 * m 1 - v 1 * m 0) +
      v 0 * m 2 * b 1 - v 0 * m 1 * b 2) * hm - (m 0 * m 2 * b 1 - m 0 * m 1 * b 2) * hv

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M]
  {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {p : M} {q : ℍ[ℝ]}

/-- **A tangent vector of the surface, seen from the combings** of a framing and of the turned
framing. -/
theorem turnVector_of_rotor (hq : Quaternion.normSq q = 1) (hG : ∀ v, G p v = F p (rotor q v))
    (hN : gradVec F h p ≠ 0) {v : TangentSpace I p} (hv : mfderiv I 𝓘(ℝ, ℝ) h p v = 0) :
    conj (phase q (unitNormal F h p)) * phase q (-unitNormal F h p) * turnVector F h p v =
      ((1 - unitNormal F h p 0 ^ 2 : ℝ) : ℂ) * turnVector G h p v := by
  set N := unitNormal F h p with hNdef
  set V := (F p).symm v with hV
  set m := √(∑ i, frameGradient F h p i ^ 2) with hm
  have hn := norm_unitNormal hN
  have hmn : ‖gradVec F h p‖ = m := norm_gradVec F h p
  have hn2 : N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq N
    rw [hn, one_pow, Fin.sum_univ_three] at h1
    simpa using h1.symm
  have h2 : ∀ i, frameGradient F h p i = m * N i := fun i => by
    rw [← gradVec_apply, ← norm_smul_unitNormal hN, hmn]
    rfl
  have h3 : ∀ i, frameGradient G h p i = m * rotor (star q) N i := fun i => by
    rw [← gradVec_apply, gradVec_of_rotor hq hG, ← norm_smul_unitNormal hN, map_smul, hmn]
    rfl
  have h4 : √(∑ i, frameGradient G h p i ^ 2) = m := by
    rw [← norm_gradVec, gradVec_of_rotor hq hG, ← hmn, ← pow_left_inj₀ (norm_nonneg _)
      (norm_nonneg _) two_ne_zero, ← real_inner_self_eq_norm_sq, inner_rotor,
      Quaternion.normSq_star, hq, real_inner_self_eq_norm_sq]
    simp
  have horth : V 0 * N 0 + V 1 * N 1 + V 2 * N 2 = 0 := by
    have h5 : ∑ i, V i * frameGradient F h p i = 0 :=
      (mfderiv_eq_sum_frameGradient F h p v).symm.trans hv
    rw [Fin.sum_univ_three, h2, h2, h2] at h5
    have h6 : m ≠ 0 := hmn ▸ norm_ne_zero_iff.2 hN
    refine (mul_eq_zero.1 (?_ : m * _ = 0)).resolve_left h6
    linear_combination h5
  have e := conj_phase_mul_phase_mul hn2 horth hq
  have h5 : turnVector F h p v = m * ⟨V 0, V 1 * N 2 - V 2 * N 1⟩ := by
    apply Complex.ext
    · simp [turnVector, ← hm, ← hV, mul_comm]
    · simp [turnVector, ← hV, h2]
      ring
  have h6 : turnVector G h p v = m * ⟨rotor (star q) V 0, rotor (star q) V 1 * rotor (star q) N 2 -
      rotor (star q) V 2 * rotor (star q) N 1⟩ := by
    apply Complex.ext
    · simp [turnVector, h4, symm_apply_of_rotor hq hG, ← hV, mul_comm]
    · simp [turnVector, symm_apply_of_rotor hq hG, ← hV, h3]
      ring
  rw [h5, h6, mul_left_comm, e, mul_left_comm]

end FurtherProofs.KuperbergFramed
