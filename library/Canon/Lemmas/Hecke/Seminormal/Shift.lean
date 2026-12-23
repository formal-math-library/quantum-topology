/-
The Hecke algebra on the last strands inside the Hecke algebra on more strands.
-/
import Canon.Lemmas.Hecke.Seminormal.BaseChange

/-!
# The shift map of Hecke algebras

The Hecke algebra on `k + l` strands contains the Hecke algebra on the first `k` strands, by
the tower map `HeckeAlgebraB.incl`, and the Hecke algebra on the last `l` strands, by the map
`HeckeAlgebraB.shift`, which sends the generator `T i` to `T (k + i)`. The two images commute
(`HeckeAlgebraB.commute_incl_shift`), so that `x ⊗ y ↦ incl x * shift y` is the map from the
tensor product of the two smaller algebras.

Both maps are compatible with the maps between Hecke algebras that are induced by homomorphisms
of the base rings.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R)

/-- The index `k + i` of a generator of the Hecke algebra on `k + l` strands, for the index `i`
of a generator of the Hecke algebra on `l` strands. -/
def shiftIdx (k : ℕ) {l : ℕ} (i : Fin (l - 1)) : Fin (k + l - 1) :=
  ⟨k + i.val, by have := i.isLt; omega⟩

@[simp]
theorem shiftIdx_val (k : ℕ) {l : ℕ} (i : Fin (l - 1)) : (shiftIdx k i).val = k + i.val :=
  rfl

/-- The shift map from the Hecke algebra on `l` strands to the Hecke algebra on `k + l`
strands: the algebra map that sends the generator `T i` to the generator `T (k + i)`, so that
the smaller algebra acts on the last `l` strands. -/
def shift (k : ℕ) {l : ℕ} : HeckeAlgebraB R a b l →ₐ[R] HeckeAlgebraB R a b (k + l) :=
  lift a b (fun i => T a b (shiftIdx k i))
    (fun _ => T_mul_self a b _)
    (fun _ _ hij => T_braid a b _ _ (by simp only [shiftIdx_val, hij]; omega))
    (fun _ _ hij => T_comm a b _ _ (by simp only [shiftIdx_val]; omega))

/-- The shift map sends the generator `T i` to the generator `T (k + i)`. -/
theorem shift_T (k : ℕ) {l : ℕ} (i : Fin (l - 1)) :
    shift a b k (T a b i) = T a b (shiftIdx k i) :=
  lift_T a b _ _ _ _ i

/-- The Hecke algebra on the first `k` strands and the Hecke algebra on the last `l` strands
commute in the Hecke algebra on `k + l` strands. -/
theorem commute_incl_shift {k l : ℕ} (x : HeckeAlgebraB R a b k) (y : HeckeAlgebraB R a b l) :
    Commute (incl a b (Nat.le_add_right k l) x) (shift a b k y) := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_left r _
  | gen i =>
    induction y using HeckeAlgebraB.induction_on with
    | scalar r =>
      rw [AlgHom.commutes]
      exact Algebra.commute_algebraMap_right r _
    | gen j =>
      rw [incl_T, shift_T]
      refine T_comm a b _ _ ?_
      have := i.isLt
      simp only [Fin.val_castLE, shiftIdx_val]
      omega
    | add y z hy hz =>
      rw [map_add]
      exact hy.add_right hz
    | mul y z hy hz =>
      rw [map_mul]
      exact hy.mul_right hz
  | add x z hx hz =>
    rw [map_add]
    exact hx.add_left hz
  | mul x z hx hz =>
    rw [map_mul]
    exact hx.mul_left hz

/-- The product of an idempotent of the Hecke algebra on the first `k` strands and an
idempotent of the Hecke algebra on the last `l` strands is an idempotent of the Hecke algebra
on `k + l` strands. -/
theorem isIdempotentElem_incl_mul_shift {k l : ℕ} {x : HeckeAlgebraB R a b k}
    {y : HeckeAlgebraB R a b l} (hx : IsIdempotentElem x) (hy : IsIdempotentElem y) :
    IsIdempotentElem (incl a b (Nat.le_add_right k l) x * shift a b k y) :=
  (hx.map (incl a b (Nat.le_add_right k l))).mul_of_commute (commute_incl_shift a b x y)
    (hy.map (shift a b k))

end HeckeAlgebraB
