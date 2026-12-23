/-
Parabolic matrices of `SL(2, ℂ)` with a given fixed point in the complex plane.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.Parabolic

/-!
# Parabolic matrices with a given fixed point

For complex numbers `p` and `c` the matrix `1 + c • !![p, -p ^ 2; 1, -p]` has determinant `1` and
trace `2`; for `c ≠ 0` its Möbius transformation `z ↦ p + (z - p) / (c (z - p) + 1)` fixes the
point `p` of the complex plane and no other point of the Riemann sphere.  For a fixed `p` these
matrices form a group isomorphic to the additive group of `ℂ`.

* `Hyperbolic.parabolicMatrix`: the matrix.
* `Hyperbolic.parabolicMatrix_mul`, `parabolicMatrix_inv`, `parabolicMatrix_zpow`: the group law.
* `Hyperbolic.moebius_parabolicMatrix_eq_one_iff`: the Möbius transformation is the identity only
  for `c = 0`.
* `Hyperbolic.trace_parabolicMatrix_mul`, `trace_translationMatrix_mul_parabolicMatrix`: the
  traces of the products of two such matrices and of a translation matrix with such a matrix.
-/

open Complex Matrix

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

/-- The matrix `1 + c • !![p, -p ^ 2; 1, -p]` of `SL(2, ℂ)`: for `c ≠ 0` a parabolic matrix whose
Möbius transformation fixes the point `p` of the complex plane. -/
def parabolicMatrix (p c : ℂ) : SpecialLinearGroup (Fin 2) ℂ :=
  ⟨!![1 + c * p, -(c * p ^ 2); c, 1 - c * p], by rw [Matrix.det_fin_two_of]; ring⟩

/-- The entries of `parabolicMatrix p c`. -/
theorem parabolicMatrix_apply (p c : ℂ) :
    parabolicMatrix p c 0 0 = 1 + c * p ∧ parabolicMatrix p c 0 1 = -(c * p ^ 2) ∧
      parabolicMatrix p c 1 0 = c ∧ parabolicMatrix p c 1 1 = 1 - c * p :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The matrix `parabolicMatrix p 0` is the identity. -/
theorem parabolicMatrix_zero (p : ℂ) : parabolicMatrix p 0 = 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := parabolicMatrix_apply p 0
  refine Geodesic.ext_entries ?_ ?_ ?_ ?_
  · rw [h00]; simp
  · rw [h01]; simp
  · rw [h10]; simp
  · rw [h11]; simp

/-- The product of two parabolic matrices with the same fixed point: the parameters add. -/
theorem parabolicMatrix_mul (p c d : ℂ) :
    parabolicMatrix p c * parabolicMatrix p d = parabolicMatrix p (c + d) := by
  obtain ⟨h00, h01, h10, h11⟩ := Geodesic.mul_entries (parabolicMatrix p c) (parabolicMatrix p d)
  obtain ⟨c00, c01, c10, c11⟩ := parabolicMatrix_apply p c
  obtain ⟨d00, d01, d10, d11⟩ := parabolicMatrix_apply p d
  obtain ⟨e00, e01, e10, e11⟩ := parabolicMatrix_apply p (c + d)
  refine Geodesic.ext_entries ?_ ?_ ?_ ?_
  · rw [h00, c00, c01, d00, d10, e00]; ring
  · rw [h01, c00, c01, d01, d11, e01]; ring
  · rw [h10, c10, c11, d00, d10, e10]; ring
  · rw [h11, c10, c11, d01, d11, e11]; ring

/-- The inverse of a parabolic matrix: the parameter changes its sign. -/
theorem parabolicMatrix_inv (p c : ℂ) : (parabolicMatrix p c)⁻¹ = parabolicMatrix p (-c) := by
  rw [inv_eq_iff_mul_eq_one, parabolicMatrix_mul, add_neg_cancel, parabolicMatrix_zero]

/-- Natural powers of a parabolic matrix. -/
theorem parabolicMatrix_pow (p c : ℂ) (n : ℕ) :
    parabolicMatrix p c ^ n = parabolicMatrix p (n * c) := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul, parabolicMatrix_zero]
  | succ n ih => rw [pow_succ, ih, parabolicMatrix_mul, Nat.cast_succ, add_mul, one_mul]

/-- Integer powers of a parabolic matrix. -/
theorem parabolicMatrix_zpow (p c : ℂ) (n : ℤ) :
    parabolicMatrix p c ^ n = parabolicMatrix p (n * c) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, parabolicMatrix_pow, Int.cast_natCast]
  | negSucc n =>
    rw [zpow_negSucc, parabolicMatrix_pow, parabolicMatrix_inv, Int.cast_negSucc, neg_mul]

/-- The Möbius transformation of `parabolicMatrix p c` is the identity only for `c = 0`. -/
theorem moebius_parabolicMatrix_eq_one_iff (p c : ℂ) :
    moebius (parabolicMatrix p c) = 1 ↔ c = 0 := by
  constructor
  · intro h
    rw [← map_one moebius] at h
    rcases coe_eq_or_eq_neg_of_moebius_eq h with e | e
    · have e10 := congrFun (congrFun e 1) 0
      rw [(parabolicMatrix_apply p c).2.2.1] at e10
      simpa using e10
    · have e10 := congrFun (congrFun e 1) 0
      rw [(parabolicMatrix_apply p c).2.2.1] at e10
      simpa using e10
  · rintro rfl
    rw [parabolicMatrix_zero, map_one]

/-- The trace of the product of two parabolic matrices with fixed points `p` and `q`. -/
theorem trace_parabolicMatrix_mul (p c q d : ℂ) :
    (parabolicMatrix p c * parabolicMatrix q d) 0 0 +
      (parabolicMatrix p c * parabolicMatrix q d) 1 1 = 2 - c * d * (p - q) ^ 2 := by
  obtain ⟨h00, -, -, h11⟩ := Geodesic.mul_entries (parabolicMatrix p c) (parabolicMatrix q d)
  obtain ⟨c00, c01, c10, c11⟩ := parabolicMatrix_apply p c
  obtain ⟨d00, d01, d10, d11⟩ := parabolicMatrix_apply q d
  rw [h00, h11, c00, c01, c10, c11, d00, d01, d10, d11]
  ring

/-- The trace of the product of the matrix of a translation and a parabolic matrix. -/
theorem trace_translationMatrix_mul_parabolicMatrix (w p c : ℂ) :
    (translationMatrix w * parabolicMatrix p c) 0 0 +
      (translationMatrix w * parabolicMatrix p c) 1 1 = 2 + c * w := by
  obtain ⟨-, h00, -, -, h11⟩ := mul_translationMatrix_apply (parabolicMatrix p c) w
  obtain ⟨c00, -, c10, c11⟩ := parabolicMatrix_apply p c
  rw [h00, h11, c00, c10, c11]
  ring

end Hyperbolic
