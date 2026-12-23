import Canon.Lemmas.FockGoncharov.Transition.PositiveMinors
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.TriangleMinors

/-!
# The tetrahedron of minors of a triangle in normal form

For a lower triangular matrix `M` the layer minors live on the points `(a, b, c, s)` with
`a + b + c + s = m`. The layer `s = 0` consists of the minors of the standard flag, the opposite
flag and the flag of `M`, the octahedron relation of Goncharov and Shen passes from one layer to
the next, and the side `b = 0` consists of the minors of the dual triple.

## Main statements

* `GarsideBaxter.DonaldsonThomas.Involution.layerMinor_octahedron`: the octahedron relation.
* `GarsideBaxter.DonaldsonThomas.Involution.layerMinor_zero`: the bottom layer.
* `GarsideBaxter.DonaldsonThomas.Involution.layerMinor_left`, `layerMinor_right`: the sides
  `a = 0` and `c = 0`.
* `GarsideBaxter.DonaldsonThomas.Involution.layerMinor_dual`: the side `b = 0`.
-/

open Matrix FockGoncharov HigherTeichmuller
open scoped MatrixGroups

namespace GarsideBaxter.DonaldsonThomas.Involution

variable {K : Type*} [Field K] {m : ℕ}

/-- The layer minor at the point `(a, m - s - a - c, c, s)` of the tetrahedron: the minor of `M`
on `c` rows from `s + a` and `c` columns from `s`, times the first `s` diagonal entries, with
the signs that make it a product of two minors of flags. -/
def layerMinor (M : Matrix (Fin m) (Fin m) K) (s a c : ℕ) : K :=
  (-1) ^ (s * c) * windowSign (m - s) s * diagProd M s *
    (windowSign (m - s - a - c) c * blockMinor (entryArray M) (s + a) s c)

variable {M : Matrix (Fin m) (Fin m) K}

/-- A leading minor of a lower triangular matrix is a product of diagonal entries. -/
private theorem blockMinor_origin (hM : M.IsLowerTriangular) {n : ℕ} (h : n ≤ m) :
    blockMinor (entryArray M) 0 0 n = diagProd M n := by
  have := blockMinor_diagonal_mul M hM (i := 0) (c := n) (by omega)
  simpa [diagProd] using this

/-- **The octahedron relation** between two layers. -/
theorem layerMinor_octahedron (M : Matrix (Fin m) (Fin m) K) {s a b c : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hc : 1 ≤ c) (h : s + a + b + c = m) :
    layerMinor M s a c * layerMinor M (s + 1) a c =
      layerMinor M s (a + 1) c * layerMinor M (s + 1) (a - 1) c +
        layerMinor M s a (c + 1) * layerMinor M (s + 1) a (c - 1) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : c ≠ 0)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, layerMinor] at *
  rw [show m - s - (a + 1) - (c + 1) = b + 1 by omega,
    show m - (s + 1) - (a + 1) - (c + 1) = b by omega,
    show m - s - (a + 1 + 1) - (c + 1) = b by omega,
    show m - (s + 1) - a - (c + 1) = b + 1 by omega,
    show m - s - (a + 1) - (c + 1 + 1) = b by omega,
    show m - (s + 1) - (a + 1) - c = b + 1 by omega,
    show s + 1 + (a + 1) = s + a + 1 + 1 by omega, show s + (a + 1 + 1) = s + a + 1 + 1 by omega,
    show s + (a + 1) = s + a + 1 by omega, show s + 1 + a = s + a + 1 by omega]
  have hcond := blockMinor_condensation (entryArray M) (s + a + 1) s c
  have sCD : ((-1 : K) ^ (s * (c + 1)) * windowSign b (c + 1)) *
      ((-1) ^ ((s + 1) * (c + 1)) * windowSign (b + 1) (c + 1)) =
      ((-1) ^ (s * (c + 1)) * windowSign (b + 1) (c + 1)) *
      ((-1) ^ ((s + 1) * (c + 1)) * windowSign b (c + 1)) := by
    ring
  have sEG : ((-1 : K) ^ (s * (c + 1 + 1)) * windowSign b (c + 1 + 1)) *
      ((-1) ^ ((s + 1) * c) * windowSign (b + 1) c) =
      ((-1) ^ (s * (c + 1)) * windowSign (b + 1) (c + 1)) *
      ((-1) ^ ((s + 1) * (c + 1)) * windowSign b (c + 1)) := by
    simp only [windowSign, mul_add, add_mul, one_mul, mul_one, pow_add]
    ring_nf
  set P := windowSign (m - s) s * diagProd M s *
    (windowSign (m - (s + 1)) (s + 1) * diagProd M (s + 1))
  linear_combination (-(P * (((-1 : K) ^ (s * (c + 1)) * windowSign (b + 1) (c + 1)) *
      ((-1) ^ ((s + 1) * (c + 1)) * windowSign b (c + 1))))) * hcond -
    P * blockMinor (entryArray M) (s + a + 1 + 1) s (c + 1) *
      blockMinor (entryArray M) (s + a + 1) (s + 1) (c + 1) * sCD -
    P * blockMinor (entryArray M) (s + a + 1) s (c + 1 + 1) *
      blockMinor (entryArray M) (s + a + 1 + 1) (s + 1) c * sEG

/-- The bottom layer consists of the minors of the triple. -/
theorem layerMinor_zero (M : Matrix (Fin m) (Fin m) K) {a b c : ℕ} (h : a + b + c = m) :
    layerMinor M 0 a c =
      (-1) ^ m.choose 2 *
        frameMinor ![1, ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), M] a b c := by
  rw [frameMinor_normalForm M h, layerMinor, show m - 0 - a - c = b by omega]
  simp [windowSign, diagProd]

/-- On the side `a = 0` of the tetrahedron a layer minor is a product of two minors of the
triple. -/
theorem layerMinor_left (hM : M.IsLowerTriangular) {s t : ℕ} (h : s + t ≤ m) :
    layerMinor M s 0 (m - s - t) =
      frameMinor ![1, ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), M] s (m - s) 0 *
        frameMinor ![1, ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), M]
          0 t (m - t) := by
  obtain ⟨u, rfl⟩ : ∃ u, m = s + t + u := ⟨m - s - t, by omega⟩
  have hdiag := blockMinor_diagonal_mul M hM (show s + u ≤ s + t + u by omega)
  rw [frameMinor_normalForm M (by omega), frameMinor_normalForm M (by omega), blockMinor_zero,
    show s + t + u - t = s + u by omega, blockMinor_origin hM (by omega), layerMinor,
    show s + t + u - s - t = u by omega, show s + t + u - s - 0 - u = t by omega,
    show s + t + u - s = t + u by omega, add_zero, ← hdiag]
  have hsign : ((-1 : K) ^ (s * u) * windowSign (t + u) s * windowSign t u) =
      windowSign (t + u) 0 * windowSign t (s + u) := by
    simp only [windowSign, ← pow_add]
    refine neg_one_pow_congr ?_
    simp only [Nat.even_add, Nat.even_mul, mul_zero, Even.zero]
    tauto
  linear_combination (diagProd M s * blockMinor (entryArray M) s s u) * hsign

/-- On the side `c = 0` of the tetrahedron a layer minor is a product of two minors of the
triple. -/
theorem layerMinor_right (hM : M.IsLowerTriangular) {s t : ℕ} (h : s + t ≤ m) :
    layerMinor M s (m - s - t) 0 =
      frameMinor ![1, ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), M] (m - t) t 0 *
        frameMinor ![1, ((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), M]
          0 (m - s) s := by
  rw [frameMinor_normalForm M (by omega), frameMinor_normalForm M (by omega), blockMinor_zero,
    blockMinor_origin hM (by omega), layerMinor, show m - s - (m - s - t) - 0 = t by omega,
    blockMinor_zero]
  simp only [mul_zero, pow_zero, one_mul, mul_one]
  ring

/-- The side `b = 0` of the tetrahedron consists of the minors of the dual triple. -/
theorem layerMinor_dual (M : GL (Fin m) K)
    (hM : (M : Matrix (Fin m) (Fin m) K).IsLowerTriangular) {a b c : ℕ} (h : a + b + c = m) :
    layerMinor (M : Matrix (Fin m) (Fin m) K) b c a =
      (-1) ^ m.choose 2 * (M : Matrix (Fin m) (Fin m) K).det *
        (-1) ^ (a.choose 2 + b.choose 2 + c.choose 2) *
          frameMinor ![((revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K), 1,
            ((contragredientGL M * revFrame : GL (Fin m) K) : Matrix (Fin m) (Fin m) K)]
              a b c := by
  have hd := frameMinor_dual_normalForm M hM h
  have hsign : ((-1 : K) ^ (b * a) * windowSign (m - b) b * windowSign 0 a) =
      (-1) ^ m.choose 2 * (-1) ^ (a.choose 2 + b.choose 2 + c.choose 2) *
        ((-1) ^ (a * (b + c) + a.choose 2) * windowSign c a) := by
    rw [show m - b = a + c by omega, show m = a + c + b by omega]
    simp only [windowSign, ← pow_add, Nat.choose_zero_succ]
    refine neg_one_pow_congr ?_
    simp only [choose_two_add, Nat.even_iff, mul_add, add_mul, zero_mul, add_zero,
      mul_comm b a, mul_comm c a]
    omega
  rw [layerMinor, show m - b - c - a = 0 by omega, show b + c = m - a by omega]
  linear_combination
    (diagProd (M : Matrix (Fin m) (Fin m) K) b *
      blockMinor (entryArray (M : Matrix (Fin m) (Fin m) K)) (m - a) b a) * hsign -
    ((-1) ^ m.choose 2 * (-1) ^ (a.choose 2 + b.choose 2 + c.choose 2)) * hd

end GarsideBaxter.DonaldsonThomas.Involution
