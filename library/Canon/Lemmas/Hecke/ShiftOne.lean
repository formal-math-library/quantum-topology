import Canon.Lemmas.Hecke.Tower

/-!
# The shift by one strand and the braid element of the Hecke algebra

The Hecke algebra on `m + 1` strands contains the Hecke algebra on the first `m` strands, by
the tower map `HeckeAlgebraB.incl`, and the Hecke algebra on the last `m` strands, by the map
`HeckeAlgebraB.shiftOne`, which sends the generator `T i` to `T (i + 1)`.  The two copies are
conjugate: the element `HeckeAlgebraB.braidElt a b n = T (n - 1) * ⋯ * T 1 * T 0` of the algebra
on `n + 1` strands, the lift of the braid that carries the first strand across the other `n`,
satisfies `braidElt n * shiftOne x = incl x * braidElt n` for every `x` on `n` strands
(`HeckeAlgebraB.braidElt_mul_shiftOne`), and it is a unit as soon as `b` is
(`HeckeAlgebraB.isUnit_braidElt`).

The target of `shiftOne` is indexed by `m + 1`, so that `shiftOne` and the one-step tower maps
act between the same algebras.
-/

namespace HeckeAlgebraB

variable {R : Type*} [CommRing R] (a b : R)

/-- The index `i + 1` of a generator of the Hecke algebra on `m + 1` strands, for the index `i`
of a generator of the Hecke algebra on `m` strands. -/
def shiftOneIdx {m : ℕ} (i : Fin (m - 1)) : Fin (m + 1 - 1) :=
  ⟨i.val + 1, by have := i.isLt; omega⟩

@[simp]
theorem shiftOneIdx_val {m : ℕ} (i : Fin (m - 1)) : (shiftOneIdx i).val = i.val + 1 :=
  rfl

/-- The shift by one strand, from the Hecke algebra on `m` strands to the Hecke algebra on
`m + 1` strands: the algebra map that sends the generator `T i` to the generator `T (i + 1)`,
so that the smaller algebra acts on the last `m` strands. -/
def shiftOne (m : ℕ) : HeckeAlgebraB R a b m →ₐ[R] HeckeAlgebraB R a b (m + 1) :=
  lift a b (fun i => T a b (shiftOneIdx i))
    (fun _ => T_mul_self a b _)
    (fun _ _ hij => T_braid a b _ _ (by simp only [shiftOneIdx_val, hij]))
    (fun _ _ hij => T_comm a b _ _ (by simp only [shiftOneIdx_val]; omega))

/-- The shift by one strand sends the generator `T i` to the generator `T (i + 1)`. -/
theorem shiftOne_T (m : ℕ) (i : Fin (m - 1)) :
    shiftOne a b m (T a b i) = T a b (shiftOneIdx i) :=
  lift_T a b _ _ _ _ i

/-- A generator `T j` commutes with the image of the Hecke algebra on `m ≤ j` strands: the
generators of the latter have index at most `m - 2`. -/
theorem commute_T_incl {m n : ℕ} (h : m ≤ n) (j : Fin (n - 1)) (hj : m ≤ j.val)
    (x : HeckeAlgebraB R a b m) : Commute (T a b j) (incl a b h x) := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes]
    exact Algebra.commute_algebraMap_right r _
  | gen i =>
    rw [incl_T]
    refine (T_comm a b _ _ ?_).symm
    have := i.isLt
    simp only [Fin.val_castLE]
    omega
  | add x y hx hy =>
    rw [map_add]
    exact hx.add_right hy
  | mul x y hx hy =>
    rw [map_mul]
    exact hx.mul_right hy

/-- The braid element of the Hecke algebra on `n + 1` strands: the product
`T (n - 1) * ⋯ * T 1 * T 0` of all the generators in decreasing order, defined by
`braidElt 0 = 1` and `braidElt (n + 1) = T n * braidElt n`, the second factor taken in the
algebra on one more strand. -/
def braidElt : ∀ n : ℕ, HeckeAlgebraB R a b (n + 1)
  | 0 => 1
  | n + 1 => T a b (n := n + 2) ⟨n, by omega⟩ * incl a b (Nat.le_succ (n + 1)) (braidElt n)

/-- The braid element on one strand is `1`. -/
@[simp]
theorem braidElt_zero : braidElt a b 0 = 1 :=
  rfl

/-- The braid element on `n + 2` strands is the last generator times the braid element on
`n + 1` strands. -/
theorem braidElt_succ (n : ℕ) :
    braidElt a b (n + 1) =
      T a b (n := n + 2) ⟨n, by omega⟩ * incl a b (Nat.le_succ (n + 1)) (braidElt a b n) :=
  rfl

/-- The braid element carries the generator `T (i + 1)` to the generator `T i`:
`T (n - 1) * ⋯ * T 0 * T (i + 1) = T i * T (n - 1) * ⋯ * T 0`. -/
theorem braidElt_mul_shiftOne_T : ∀ (n : ℕ) (i : Fin (n - 1)),
    braidElt a b n * shiftOne a b n (T a b i) =
      incl a b (Nat.le_succ n) (T a b i) * braidElt a b n
  | 0, i => absurd i.isLt (Nat.not_lt_zero _)
  | n + 1, ⟨i, hi⟩ => by
    have hi' : i < n := by omega
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · -- both generators lie in the algebra on `n + 1` strands
      have h1 : shiftOne a b (n + 1) (T a b ⟨i, hi⟩) =
          incl a b (Nat.le_succ (n + 1)) (shiftOne a b n (T a b ⟨i, by omega⟩)) := by
        rw [shiftOne_T, shiftOne_T, incl_T]
        rfl
      have h2 : incl a b (Nat.le_succ (n + 1)) (T a b ⟨i, hi⟩) =
          incl a b (Nat.le_succ (n + 1)) (incl a b (Nat.le_succ n) (T a b ⟨i, by omega⟩)) := by
        rw [incl_T, incl_T, incl_T]
        rfl
      have h3 : Commute (T a b (n := n + 2) ⟨n, by omega⟩)
          (incl a b (Nat.le_succ (n + 1))
            (incl a b (Nat.le_succ n) (T a b ⟨i, by omega⟩))) := by
        rw [incl_incl]
        exact commute_T_incl a b _ _ le_rfl _
      rw [braidElt_succ, h1, h2, mul_assoc, ← map_mul,
        braidElt_mul_shiftOne_T n ⟨i, by omega⟩, map_mul, ← mul_assoc, h3.eq, mul_assoc]
    · -- `i + 1 = n`: the braid relation
      obtain rfl : n = i + 1 := by omega
      have h1 : shiftOne a b (i + 1 + 1) (T a b ⟨i, hi⟩) =
          T a b (n := i + 3) ⟨i + 1, by omega⟩ := by
        rw [shiftOne_T]
        rfl
      have h2 : incl a b (Nat.le_succ (i + 1 + 1)) (T a b ⟨i, hi⟩) =
          T a b (n := i + 3) ⟨i, by omega⟩ := by
        rw [incl_T]
        rfl
      have h3 : incl a b (Nat.le_succ (i + 1 + 1)) (T a b (n := i + 2) ⟨i, by omega⟩) =
          T a b (n := i + 3) ⟨i, by omega⟩ := by
        rw [incl_T]
        rfl
      have h4 : Commute (T a b (n := i + 3) ⟨i + 1, by omega⟩)
          (incl a b (Nat.le_succ (i + 1 + 1))
            (incl a b (Nat.le_succ (i + 1)) (braidElt a b i))) := by
        rw [incl_incl]
        exact commute_T_incl a b _ _ le_rfl _
      have h5 := T_braid a b (n := i + 3) ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl
      rw [h1, h2, braidElt_succ, braidElt_succ, map_mul, h3]
      calc T a b (n := i + 3) ⟨i + 1, by omega⟩ * (T a b (n := i + 3) ⟨i, by omega⟩ *
              incl a b (Nat.le_succ (i + 1 + 1))
                (incl a b (Nat.le_succ (i + 1)) (braidElt a b i))) *
            T a b (n := i + 3) ⟨i + 1, by omega⟩
          = T a b (n := i + 3) ⟨i + 1, by omega⟩ * T a b (n := i + 3) ⟨i, by omega⟩ *
              T a b (n := i + 3) ⟨i + 1, by omega⟩ *
              incl a b (Nat.le_succ (i + 1 + 1))
                (incl a b (Nat.le_succ (i + 1)) (braidElt a b i)) := by
            rw [mul_assoc, mul_assoc, ← h4.eq]
            simp only [mul_assoc]
        _ = T a b (n := i + 3) ⟨i, by omega⟩ * (T a b (n := i + 3) ⟨i + 1, by omega⟩ *
              (T a b (n := i + 3) ⟨i, by omega⟩ *
                incl a b (Nat.le_succ (i + 1 + 1))
                  (incl a b (Nat.le_succ (i + 1)) (braidElt a b i)))) := by
            rw [← h5]
            simp only [mul_assoc]

/-- The braid element conjugates the Hecke algebra on the last `n` strands onto the Hecke
algebra on the first `n` strands: `braidElt n * shiftOne x = incl x * braidElt n`. -/
theorem braidElt_mul_shiftOne (n : ℕ) (x : HeckeAlgebraB R a b n) :
    braidElt a b n * shiftOne a b n x = incl a b (Nat.le_succ n) x * braidElt a b n := by
  induction x using HeckeAlgebraB.induction_on with
  | scalar r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | gen i => exact braidElt_mul_shiftOne_T a b n i
  | add x y hx hy => rw [map_add, map_add, mul_add, add_mul, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]

/-- If `b` is a unit then every generator of the Hecke algebra is a unit. -/
theorem isUnit_T (hb : IsUnit b) {n : ℕ} (i : Fin (n - 1)) : IsUnit (T a b i) := by
  let _ := hb.invertible
  exact isUnit_iff_exists.mpr ⟨_, T_mul_inv a b i, inv_mul_T a b i⟩

/-- If `b` is a unit then the braid element is a unit. -/
theorem isUnit_braidElt (hb : IsUnit b) : ∀ n : ℕ, IsUnit (braidElt a b n)
  | 0 => isUnit_one
  | n + 1 => (isUnit_T a b hb _).mul ((isUnit_braidElt hb n).map (incl a b (Nat.le_succ (n + 1))))

end HeckeAlgebraB
