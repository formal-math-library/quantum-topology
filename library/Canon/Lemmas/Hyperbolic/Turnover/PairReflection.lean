/-
Comparing products of two reflections.
-/
import Canon.Lemmas.Hyperbolic.Turnover.NormalPair

/-!
# Products of two reflections under isometries, and two of them with a common plane

An isometry that carries the pairings with two normals to those with two others conjugates the
product of the reflections in the first pair to that of the second.  The traceless parts of two
such products with a common second plane have the real product `-(⟨k, k'⟩ + c c')`.

## Main results

* `Hyperbolic.Turnover.conj_normalRotation`: the conjugation.
* `Hyperbolic.Turnover.dot_normalAxis_of_common`: the product.
-/

open Matrix UpperHalfSpace UpperHalfSpace.TruncatedTetrahedron
open scoped MatrixGroups

noncomputable section

namespace Hyperbolic

namespace Turnover

open Hyperbolic.UpperHalfSpace

/-- The pairing of a vector with the image of another under two reflections. -/
theorem pairing_reflect_reflect_right (u v x z : Fin 4 → ℝ) :
    minkowskiPairing z (reflect u (reflect v x)) = minkowskiPairing z x +
      2 * minkowskiPairing v x * minkowskiPairing z v +
      2 * (minkowskiPairing u x + 2 * minkowskiPairing v x * minkowskiPairing u v) *
        minkowskiPairing z u := by
  simp only [reflect, minkowskiPairing_add_right, minkowskiPairing_smul_right]

/-- **Intertwined rotations.** -/
theorem conj_normalRotation {G : UpperHalfSpace ≃ᵢ UpperHalfSpace} {n n' : Fin 4 → Fin 4 → ℝ}
    (hn : ∀ i, minkowskiPairing (n i) (n i) = -1) (hn' : ∀ i, minkowskiPairing (n' i) (n' i) = -1)
    {a b a' b' : Fin 4}
    (h3 : ∀ X, minkowskiPairing (sheetVector (G X)) (n' (faceThird a' b')) =
      minkowskiPairing (sheetVector X) (n (faceThird a b)))
    (h4 : ∀ X, minkowskiPairing (sheetVector (G X)) (n' (faceFourth a' b')) =
      minkowskiPairing (sheetVector X) (n (faceFourth a b)))
    (hc : normalCos n' a' b' = normalCos n a b) :
    G * moebius (normalRotation n hn a b) * G⁻¹ = moebius (normalRotation n' hn' a' b') := by
  refine IsometryEquiv.ext fun Y => ?_
  obtain ⟨X, rfl⟩ := G.surjective Y
  simp only [IsometryEquiv.mul_apply, IsometryEquiv.inv_apply_self, moebius_apply]
  set Z := normalRotation n hn a b • X with hZ
  have key : minkowskiPairing (sheetVector (G Z))
      (sheetVector (normalRotation n' hn' a' b' • G X)) =
        minkowskiPairing (sheetVector Z) (sheetVector Z) := by
    conv_rhs => rw [hZ]; arg 2; rw [sheetVector_normalRotation_smul]
    rw [sheetVector_normalRotation_smul, pairing_reflect_reflect_right,
      pairing_reflect_reflect_right, ← hZ, h3, h4,
      minkowskiPairing_comm (n' (faceFourth a' b')), minkowskiPairing_comm (n' (faceThird a' b'))
        (sheetVector _), h3, h4, minkowskiPairing_comm (n (faceFourth a b)),
      minkowskiPairing_comm (n (faceThird a b)) (sheetVector _), ← cosh_dist_eq_pairing, G.dist_eq,
      cosh_dist_eq_pairing]
    simp only [normalCos] at hc
    rw [hc]
  rw [sheetVector_self, ← cosh_dist_eq_pairing, ← Real.cosh_zero] at key
  exact dist_eq_zero.1 (Real.cosh_strictMonoOn.injOn (Set.mem_Ici.2 dist_nonneg)
    (Set.mem_Ici.2 le_rfl) key)

/-- The trace of a product with an adjugate is the pairing. -/
theorem trace_herm_mul_adjugate (x y : Fin 4 → ℝ) :
    (herm x * (herm y).adjugate).trace = 2 * (minkowskiPairing x y : ℂ) := by
  rw [adjugate_herm, herm, minkowskiPairing]
  simp [trace_fin_two]
  linear_combination (2 * ((x 2 : ℂ) * y 2)) * Complex.I_sq

/-- **Two axes with a common second plane.** -/
theorem dot_normalAxis_of_common {n n' : Fin 4 → Fin 4 → ℝ}
    (hn : ∀ i, minkowskiPairing (n i) (n i) = -1) {a b a' b' : Fin 4}
    (h : n' (faceFourth a' b') = n (faceFourth a b)) :
    dot (normalAxis n a b) (normalAxis n' a' b') =
      -((minkowskiPairing (n (faceThird a b)) (n' (faceThird a' b')) +
        normalCos n a b * normalCos n' a' b' : ℝ) : ℂ) := by
  obtain ⟨k, hk⟩ : ∃ k, k = n (faceThird a b) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = n' (faceThird a' b') := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = n (faceFourth a b) := ⟨_, rfl⟩
  have hmm : minkowskiPairing m m = -1 := hm ▸ hn _
  have hcard : Fintype.card (Fin 2) ≠ 1 := by simp
  have hmid : herm k * (herm m).adjugate * (herm y * (herm m).adjugate) =
      herm k * (herm (reflect m y)).adjugate := by
    rw [herm_reflect hmm, adjugate_mul_distrib, adjugate_mul_distrib,
      adjugate_adjugate _ hcard]
    simp [mul_assoc]
  have h1 : minkowskiPairing k (reflect m y) =
      minkowskiPairing k y + 2 * minkowskiPairing m y * minkowskiPairing k m := by
    simp only [reflect, minkowskiPairing_add_right, minkowskiPairing_smul_right]
  rw [dot, normalAxis, normalAxis, normalCos, normalCos, h, ← hk, ← hy, ← hm]
  simp only [sub_mul, mul_sub, trace_sub, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, trace_smul, hmid, trace_herm_mul_adjugate, h1, trace_one,
    smul_eq_mul]
  rw [minkowskiPairing_comm m y]
  push_cast
  simp
  ring

end Turnover

end Hyperbolic
