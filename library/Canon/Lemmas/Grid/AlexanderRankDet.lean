/-
The Alexander polynomial of a knot from the matrix of winding powers of a grid diagram.
-/
import Canon.Lemmas.Alexander.ClosedBraid
import Canon.Lemmas.Burau.Rep
import Canon.Lemmas.Grid.ClosedBraid
import Canon.Lemmas.Grid.JumpBurau
import Canon.Lemmas.Grid.StateSumDet

/-!
# The determinant of the winding powers of a grid diagram

For a grid diagram of grid number `k + 1` of a knot the determinant of the powers
`T ^ rankBefore i j` is `(T - 1) ^ k` times the Alexander polynomial, up to a unit.

## Main results

* `Grid.Diagram.associated_det_rankBefore`.
-/

open scoped Manifold LaurentPolynomial
open Metric LaurentPolynomial

namespace Grid.Diagram

/-- **The determinant of the winding powers of a knot diagram** is `(T - 1) ^ k` times every
Alexander polynomial of the knot, up to a unit. -/
theorem associated_det_rankBefore {k : ℕ} {G : Diagram (k + 1)}
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hG : G.Presents K)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsAlexanderPolynomial ↥K.complement Δ) :
    Associated (Matrix.of fun i j : Fin (k + 1) => (T 1 : ℤ[T;T⁻¹]) ^ G.rankBefore i j).det
      ((T 1 - 1) ^ k * Δ) := by
  classical
  obtain ⟨start, L, hL, hiso⟩ := hG
  obtain ⟨C, hC, hLC⟩ := G.exists_isClosedBraid_isotopic L start hL
  set β := Braid.BraidGroup.mk G.braidStrands (FreeGroup.mk G.braidWord)
  obtain ⟨j, hj⟩ := (Alexander.isAlexanderPolynomial_iff_of_isClosure
    (hiso.symm.trans hLC.toSphere) (β := β) (k := C)
    ⟨G.braidWord, C, rfl, hC, Knot.Link.IsotopicB.refl _⟩ Δ).1 hΔ
  have h := G.det_submatrix_jumpMatrix Burau.tUnit
  have hu : (Burau.tUnit : ℤ[T;T⁻¹]) = T 1 := Burau.tUnit_val
  rw [hu] at h
  rw [G.det_pow_rankBefore, h]
  have hA : Associated (Burau.alex Burau.tUnit 1 β) Δ := by
    have h1 : Associated (Burau.alex Burau.tUnit 1 β) (Burau.alexander β) := by
      rw [Burau.alexander_eq]
      exact associated_unit_mul_right _ _ (isUnit_T _)
    refine h1.trans ?_
    rcases hj with rfl | rfl
    · exact associated_unit_mul_right _ _ (isUnit_T _)
    · exact (associated_unit_mul_right _ _ (isUnit_T _)).neg_right
  refine Associated.mul_left _ (Associated.trans ?_ hA)
  have hp : IsUnit (∏ i : Fin (k + 1), (T 1 : ℤ[T;T⁻¹]) ^ G.rankBefore (i + 1) (G.O i)) :=
    Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one
      fun i _ => (isUnit_T 1).pow _
  rcases Int.units_eq_one_or (Equiv.Perm.sign G.O) with hs | hs <;> rw [hs]
  · simpa using associated_unit_mul_left _ _ hp
  · simpa using (associated_unit_mul_left _ _ hp).neg_left

end Grid.Diagram
