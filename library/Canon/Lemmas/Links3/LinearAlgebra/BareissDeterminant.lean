/-
Fraction-free elimination gives the determinant.
-/
import Canon.Lemmas.Matrix.Bareiss
import Canon.Published3.LinearAlgebra.BareissDeterminant

/-!
# Fraction-free elimination gives the determinant

During the elimination every minor of size `r + 1` of the matrix is divisible by the `r`-th power of
the pivot before. By Chio's condensation this passes on to the next round, and the quotient of the
determinant by that power does not change, up to the sign of the exchange of rows.

## Main result

* `Published3.bareissDet_eq_det`: the elimination gives the determinant.
-/

namespace Published3

open Matrix

variable {R : Type*} [EuclideanDomain R]

/-- The state of the elimination: the pivot before is not zero, and its powers divide the minors. -/
structure IsBareissState {n : ℕ} (p : R) (A : Matrix (Fin n) (Fin n) R) : Prop where
  ne_zero : p ≠ 0
  dvd_minor : ∀ (r : ℕ) (f g : Fin (r + 1) → Fin n), p ^ r ∣ (A.submatrix f g).det

/-- The division in a round is exact. -/
theorem IsBareissState.mul_bareissRound {n : ℕ} {p : R} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (h : IsBareissState p A) (i j : Fin n) :
    p * bareissRound p A i j = A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ := by
  have h1 := h.dvd_minor 1 ![0, i.succ] ![0, j.succ]
  rw [det_fin_two, pow_one] at h1
  have h2 : p ∣ A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ := by
    simpa [mul_comm (A i.succ 0)] using h1
  exact EuclideanDomain.mul_div_cancel' h.ne_zero h2

/-- Every minor of the next matrix is given by a minor of size one more. -/
theorem IsBareissState.minor_bareissRound {n r : ℕ} {p : R}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : IsBareissState p A) (f g : Fin r → Fin n) :
    A 0 0 * (p ^ r * ((bareissRound p A).submatrix f g).det) =
      A 0 0 ^ r * (A.submatrix (Fin.cons 0 (Fin.succ ∘ f)) (Fin.cons 0 (Fin.succ ∘ g))).det := by
  set M := A.submatrix (Fin.cons 0 (Fin.succ ∘ f)) (Fin.cons 0 (Fin.succ ∘ g))
  have h1 : p • (bareissRound p A).submatrix f g =
      of fun i j => M 0 0 * M i.succ j.succ - M i.succ 0 * M 0 j.succ :=
    ext fun i j => h.mul_bareissRound (f i) (g j)
  have h2 := det_chio M
  rwa [← h1, det_smul, Fintype.card_fin] at h2

/-- The state of the elimination passes on to the next round. -/
theorem IsBareissState.next {n : ℕ} {p : R} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (h : IsBareissState p A) (hA : A 0 0 ≠ 0) : IsBareissState (A 0 0) (bareissRound p A) := by
  refine ⟨hA, fun r f g => ?_⟩
  have h1 := h.minor_bareissRound f g
  obtain ⟨m, hm⟩ := h.dvd_minor (r + 1) (Fin.cons 0 (Fin.succ ∘ f)) (Fin.cons 0 (Fin.succ ∘ g))
  rw [hm] at h1
  refine ⟨m, mul_left_cancel₀ (mul_ne_zero hA (pow_ne_zero (r + 1) h.ne_zero)) ?_⟩
  linear_combination h1

/-- An exchange of rows keeps the state of the elimination. -/
theorem IsBareissState.submatrix {n : ℕ} {p : R} {A : Matrix (Fin n) (Fin n) R}
    (h : IsBareissState p A) (σ : Equiv.Perm (Fin n)) : IsBareissState p (A.submatrix σ id) :=
  ⟨h.ne_zero, fun r f g => h.dvd_minor r (σ ∘ f) g⟩

/-- What the elimination makes of a matrix, in terms of its determinant. -/
theorem pow_mul_bareissPivot [DecidableEq R] : ∀ (n : ℕ) {p : R} {A : Matrix (Fin n) (Fin n) R},
    IsBareissState p A → p ^ n * bareissPivot n p A = p * A.det
  | 0, p, A, _ => by simp [bareissPivot]
  | n + 1, p, A, h => by
    rw [bareissPivot]
    split
    · next hnone =>
      have h0 : ∀ i, A i 0 = 0 := by simpa using hnone
      rw [mul_zero, det_eq_zero_of_column_eq_zero 0 h0, mul_zero]
    · next i hi =>
      have hpiv : A i 0 ≠ 0 := by simpa using List.find?_some hi
      set B := A.submatrix (Equiv.swap 0 i) id with hB
      have hB0 : B 0 0 = A i 0 := by simp [hB]
      have hdet : B.det = (if i = 0 then 1 else -1) * A.det := by
        rw [hB, det_permute]
        by_cases h0 : i = 0
        · simp [h0]
        · simp [h0, Equiv.Perm.sign_swap (Ne.symm h0)]
      have h1 := (h.submatrix (Equiv.swap 0 i)).next (hB0.trans_ne hpiv)
      have h2 := pow_mul_bareissPivot n h1
      have h3 := (h.submatrix (Equiv.swap 0 i)).minor_bareissRound (id : Fin n → Fin n) id
      have hid : (Fin.cons 0 (Fin.succ ∘ id) : Fin (n + 1) → Fin (n + 1)) = id := by
        ext j
        cases j using Fin.cases <;> rfl
      rw [hid, submatrix_id_id, submatrix_id_id, ← hB, hB0, hdet] at h3
      rw [← hB, hB0] at h2
      refine mul_left_cancel₀ (pow_ne_zero n hpiv) ?_
      split_ifs at h3 ⊢
      · linear_combination p ^ (n + 1) * h2 + p * h3
      · linear_combination -p ^ (n + 1) * h2 - p * h3

/-- **Fraction-free elimination gives the determinant.** -/
theorem bareissDet_eq_det [DecidableEq R] {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    bareissDet A = A.det := by
  have h := pow_mul_bareissPivot n (p := 1) (A := A) ⟨one_ne_zero, fun r f g => by simp⟩
  rwa [one_pow, one_mul, one_mul] at h

end Published3
