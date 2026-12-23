/-
Rotations between homotopic framings come from unit quaternions.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.MetricPath
import Canon.Lemmas.FurtherProofs.KuperbergFramed.RotationRatio
import Canon.Lemmas.FurtherProofs.KuperbergFramed.TwistQuaternion

/-!
# Rotations between homotopic framings

When a framing of a three-manifold is turned by rotations and the new framing is homotopic to the
old one, then the rotations are the actions of a continuous family of unit quaternions.

## Main results

* `FurtherProofs.KuperbergFramed.exists_rotor_of_inner`: rotations are actions of quaternions.
* `FurtherProofs.KuperbergFramed.exists_lift_of_framingHomotopic`: the family.
-/

open Set Manifold Manifold3.KKT
open scoped Manifold ContDiff Quaternion

namespace FurtherProofs.KuperbergFramed

/-- A positive endomorphism that keeps scalar products is the action of a unit quaternion. -/
theorem exists_rotor_of_inner {B : EndThree} (hdet : 0 < B.det)
    (hB : ∀ u v, inner ℝ (B u) (B v) = inner ℝ u v) :
    ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ B = rotor q := by
  have ho : Orthonormal ℝ fun i => B (EuclideanSpace.single i 1) := by
    refine orthonormal_iff_ite.2 fun i j => ?_
    rw [hB, ← orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal i j]
    simp
  obtain ⟨q, hq, h⟩ := exists_rotor_of_orthonormal ho (hdet.trans_eq (det_eq_basis_det B))
  refine ⟨q, hq, ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_)⟩
  simp [h]

/-- The action of a unit quaternion keeps scalar products. -/
theorem inner_eq_of_rotor {B : EndThree} (hB : ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ B = rotor q)
    (u v : VecThree) : inner ℝ (B u) (B v) = inner ℝ u v := by
  obtain ⟨q, hq, rfl⟩ := hB
  rw [inner_rotor, hq, one_pow, one_mul]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {F : (p : M) → VecThree ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {R : M → EndThree}

/-- **Rotations between homotopic framings** come from a continuous family of unit quaternions. On a
connected set on which the framings are equal it may be taken to be one. -/
theorem exists_lift_of_framingHomotopic
    (hR1 : ∀ p, ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ R p = rotor q)
    (hF : FramingHomotopic o F (frameMul F R)) {K : Set M} (hK : IsPreconnected K)
    (hRK : ∀ p ∈ K, R p = 1) :
    ∃ f : M → ℍ[ℝ], Continuous f ∧ (∀ p, Quaternion.normSq (f p) = 1 ∧ R p = rotor (f p)) ∧
      ∀ p ∈ K, f p = 1 := by
  obtain ⟨G, hG, hGf, rfl, h1⟩ := hF
  let A : unitInterval × M → EndThree := fun z => frameRatio (G 0) (G z.1) z.2
  have hA : Continuous A := continuous_frameRatio hG (hGf 0)
  have hdet (z) : 0 < (A z).det := det_frameRatio_pos ((hGf 0).2 z.2) ((hGf z.1).2 z.2)
  have hA0 (p) : A (0, p) = 1 := by
    ext v
    simp [A, frameRatio_apply]
  have hA1 (p) : A (1, p) = R p := by
    have hb : Function.Bijective (R p) := by
      obtain ⟨q, hq, e⟩ := hR1 p
      exact bijective_of_det_pos (by rw [e, det_rotor, hq, one_pow]; exact one_pos)
    ext1 v
    rw [frameRatio_apply, h1, frameMul_apply _ _ hb, LinearEquiv.symm_apply_apply]
  obtain ⟨T, hT, hTdet, hTi, -, -, hT1⟩ :=
    exists_gramSchmidt_path (EuclideanSpace.basisFun (Fin 3) ℝ) hA hdet
  -- the path of rotations
  let B : unitInterval × M → EndThree := fun z => A z * T (1, z)
  have hB (z) : ∃ q : ℍ[ℝ], Quaternion.normSq q = 1 ∧ B z = rotor q := by
    refine exists_rotor_of_inner ?_ fun u v => ?_
    · have h : (B z).det = (A z).det * (T (1, z)).det := LinearMap.det_comp _ _
      exact h ▸ mul_pos (hdet z) (hTdet _)
    · simpa [B] using hTi (1, z) u v
  have hBA (z) (h : ∀ u v, inner ℝ (A z u) (A z v) = inner ℝ u v) : B z = A z := by
    simp only [B, hT1 (1, z) (.inr h), mul_one]
  obtain ⟨Q, hQ, hQ1, hQ0⟩ := exists_lift_rotor_path (R := B)
    (hA.mul (hT.comp (Continuous.prodMk_right 1))) hB fun p =>
      (hBA _ fun u v => by simp [hA0]).trans (hA0 p)
  have hQR (p) : R p = rotor (Q (1, p)) := by
    rw [← (hQ1 _).2, hBA _ fun u v => ?_, hA1]
    rw [hA1]
    exact inner_eq_of_rotor (hR1 p) u v
  have hQK (p) (hp : p ∈ K) : Q (1, p) = 1 ∨ Q (1, p) = -1 :=
    eq_one_or_of_rotor_eq_one (hQ1 _).1 ((hQR p).symm.trans (hRK p hp))
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨fun p => Q (1, p), by fun_prop, fun p => ⟨(hQ1 _).1, hQR p⟩, fun p hp => hp.elim⟩
  have hc (p) (hp : p ∈ K) : Q (1, p) = Q (1, x) := by
    refine hK.constant_of_mapsTo (T := {1, -1}) (toFinite _).isDiscrete (f := fun p => Q (1, p))
      (by fun_prop) hQK hp hx
  rcases hQK x hx with h | h
  · exact ⟨fun p => Q (1, p), by fun_prop, fun p => ⟨(hQ1 _).1, hQR p⟩, fun p hp =>
      (hc p hp).trans h⟩
  · exact ⟨fun p => -Q (1, p), by fun_prop, fun p => ⟨by rw [Quaternion.normSq_neg, (hQ1 _).1],
      by rw [rotor_neg, hQR]⟩, fun p hp => neg_eq_iff_eq_neg.2 ((hc p hp).trans h)⟩

end FurtherProofs.KuperbergFramed
