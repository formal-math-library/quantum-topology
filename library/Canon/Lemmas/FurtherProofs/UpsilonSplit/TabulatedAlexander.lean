/-
Braids whose Alexander polynomial is a unit, from a table of the reduced Burau matrix.
-/
import Canon.Lemmas.Burau.ListUnit

/-!
# A unit Alexander polynomial from a tabulated matrix

The matrix `ρ̄(β) - 1` of a braid word, times a power of `t`, is compared entry by entry with a
table of short coefficient lists, and only the determinant of the table is expanded.  If this
determinant is `± (1 + t + ⋯ + t ^ (m - 1))` times a power of `t`, the Alexander polynomial of the
braid is a unit.  Splitting the computation keeps every evaluation by the kernel small.

## Main results

* `FurtherProofs.UpsilonSplit.isUnit_alexander_of_table`.
-/

open LaurentPolynomial Finset Burau

namespace FurtherProofs.UpsilonSplit

/-- The entry of a table of coefficient lists, empty outside the table. -/
def tableEntry (t : List (List (List ℤ))) (i j : ℕ) : List ℤ :=
  (t.getD i []).getD j []

/-- The value of a list that starts with zeros. -/
theorem polyAt_replicate_zero_append {R : Type*} [CommRing R] (x : R) (a : ℕ) (p : List ℤ) :
    polyAt x (List.replicate a 0 ++ p) = x ^ a * polyAt x p := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.cons_append, polyAt, ih, Int.cast_zero, pow_succ]
    ring

/-- **A unit Alexander polynomial**, checked on a table: up to the factor `t ^ a` the table `T` is
the matrix of the braid word less one, and its determinant is `± t ^ b (1 + ⋯ + t ^ (m - 1))`. -/
theorem isUnit_alexander_of_table {m : ℕ} (hm : 0 < m) (w : List (Fin (m - 1) × Bool)) (a b : ℕ)
    {s : ℤ} (hs : IsUnit s) (t : List (List (List ℤ)))
    (ht : ∀ i < m - 1, ∀ j < m - 1,
      polyEqv (subOneEntry (m - 1) (w.map fun l => (l.1.val, l.2)) i j)
        (List.replicate a 0 ++ tableEntry t i j) = true)
    (h : polyEqv (polyDet (m - 1) (tableEntry t))
      (List.replicate b 0 ++ List.replicate m s) = true) :
    IsUnit (alexander (Braid.BraidGroup.mk m (FreeGroup.mk w))) := by
  set β := Braid.BraidGroup.mk m (FreeGroup.mk w)
  have hpow := congrArg Matrix.det (pow_smul_sub_one_eq_of (T 1 : ℤ[T;T⁻¹]) (reducedBurau m)
    (fun i => reducedBurau_σ_val i) w)
  have hM : (Matrix.of fun i j : Fin (m - 1) => polyAt (T 1 : ℤ[T;T⁻¹])
      (subOneEntry (m - 1) (w.map fun l => (l.1.val, l.2)) i j)) =
      (T 1 : ℤ[T;T⁻¹]) ^ a •
        Matrix.of fun i j : Fin (m - 1) => polyAt (T 1 : ℤ[T;T⁻¹]) (tableEntry t i j) := by
    ext1 i j
    rw [Matrix.of_apply, polyAt_eq_of_polyEqv _ _ _ (ht i i.2 j j.2),
      polyAt_replicate_zero_append]
    rfl
  rw [Matrix.det_smul, Fintype.card_fin, hM, Matrix.det_smul, Fintype.card_fin, det_of_polyAt,
    polyAt_eq_of_polyEqv _ _ _ h, polyAt_replicate_append_replicate,
    ← sum_range_T_mul_alex hm β] at hpow
  have hsum : (∑ j ∈ range m, (T 1 : ℤ[T;T⁻¹]) ^ j) = ∑ j ∈ range m, T (j : ℤ) := by
    simp [T_pow]
  rw [hsum] at hpow
  have key : ((T 1 : ℤ[T;T⁻¹]) ^ w.countP (fun a => !a.2)) ^ (m - 1) *
      ((-1) ^ (m - 1) * alex tUnit 1 β) =
        ((T 1) ^ a) ^ (m - 1) * ((T 1) ^ b * (s : ℤ[T;T⁻¹])) :=
    mul_left_cancel₀ (sum_range_T_ne_zero hm) (by linear_combination hpow)
  have hu : IsUnit (((T 1 : ℤ[T;T⁻¹]) ^ a) ^ (m - 1) * ((T 1) ^ b * (s : ℤ[T;T⁻¹]))) :=
    (((isUnit_T 1).pow a).pow _).mul
      (((isUnit_T 1).pow b).mul (hs.map (Int.castRingHom ℤ[T;T⁻¹])))
  rw [← key] at hu
  rw [alexander_eq]
  exact (isUnit_T _).mul (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu))

end FurtherProofs.UpsilonSplit
