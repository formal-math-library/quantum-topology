/-
The shift of a Hecke algebra by one strand is conjugate to the tower map.
-/
import Canon.Lemmas.Hecke.Seminormal.Shift
import Canon.Lemmas.Hecke.ShiftOne

/-!
# The shift by one strand is conjugate to the tower map

In the Hecke algebra on `1 + m` strands let `c = T_0 T_1 ⋯ T_{m-1}` be the product of all the
generators in their order (`HeckeAlgebraB.prefixProd`). The braid relations give
`c * T_i = T_{i+1} * c` for `i < m - 1`, so that `c * incl h = shift h * c` for every element `h`
of the Hecke algebra on `m` strands (`HeckeAlgebraB.prefixProd_mul_incl`): the Hecke algebra on
the first `m` strands and the Hecke algebra on the last `m` strands are conjugate. When the
parameter `b` of the quadratic relation `T ^ 2 = a T + b` is a unit, the generators
(`HeckeAlgebraB.isUnit_T`) and hence `c` are units (`HeckeAlgebraB.isUnit_prefixProd`).
-/

namespace HeckeAlgebraB

open ContentRep

variable {R : Type*} [CommRing R] (a b : R)

/-- The product `T_0 T_1 ⋯ T_{p-1}` of the first `p` generators of the Hecke algebra on `N`
strands, in their order. -/
def prefixProd (N : ℕ) : ℕ → HeckeAlgebraB R a b N
  | 0 => 1
  | p + 1 => prefixProd N p * genN a b N p

@[simp]
theorem prefixProd_zero (N : ℕ) : prefixProd a b N 0 = 1 := rfl

theorem prefixProd_succ (N p : ℕ) :
    prefixProd a b N (p + 1) = prefixProd a b N p * genN a b N p := rfl

/-- A generator beyond the first `p + 1` commutes with the product of the first `p`
generators. -/
theorem genN_mul_prefixProd {N p j : ℕ} (hpj : p < j) (hj : j < N - 1) :
    genN a b N j * prefixProd a b N p = prefixProd a b N p * genN a b N j := by
  induction p with
  | zero => rw [prefixProd_zero, mul_one, one_mul]
  | succ p ih =>
    have hp : p < N - 1 := by omega
    rw [prefixProd_succ, ← mul_assoc, ih (by omega), mul_assoc, mul_assoc]
    congr 1
    rw [genN_of_lt a b hj, genN_of_lt a b hp]
    exact (T_comm a b ⟨p, hp⟩ ⟨j, hj⟩ (by simp only; omega)).symm

/-- The product of the first `p` generators moves the generator `T_i`, `i + 1 < p`, to
`T_{i+1}`. -/
theorem prefixProd_mul_genN {N p i : ℕ} (hi : i + 1 < p) (hp : p ≤ N - 1) :
    prefixProd a b N p * genN a b N i = genN a b N (i + 1) * prefixProd a b N p := by
  induction p with
  | zero => omega
  | succ p ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
    · have hcomm : genN a b N p * genN a b N i = genN a b N i * genN a b N p := by
        rw [genN_of_lt a b (show p < N - 1 by omega), genN_of_lt a b (show i < N - 1 by omega)]
        exact (T_comm a b ⟨i, by omega⟩ ⟨p, by omega⟩ (by simp only; omega)).symm
      rw [prefixProd_succ, mul_assoc, hcomm, ← mul_assoc, ih h (by omega), mul_assoc]
    · subst h
      have hbr : genN a b N i * genN a b N (i + 1) * genN a b N i =
          genN a b N (i + 1) * genN a b N i * genN a b N (i + 1) := by
        rw [genN_of_lt a b (show i + 1 < N - 1 by omega), genN_of_lt a b (show i < N - 1 by omega)]
        exact T_braid a b ⟨i, by omega⟩ ⟨i + 1, by omega⟩ rfl
      have hc := genN_mul_prefixProd a b (N := N) (Nat.lt_succ_self i) (by omega)
      calc prefixProd a b N (i + 1 + 1) * genN a b N i
          = prefixProd a b N i * (genN a b N i * genN a b N (i + 1) * genN a b N i) := by
            simp only [prefixProd_succ, mul_assoc]
        _ = prefixProd a b N i * genN a b N (i + 1) * genN a b N i * genN a b N (i + 1) := by
            rw [hbr]
            simp only [mul_assoc]
        _ = genN a b N (i + 1) * prefixProd a b N (i + 1 + 1) := by
            rw [← hc]
            simp only [prefixProd_succ, mul_assoc]

/-- If the parameter `b` is a unit, the product of the first `p` generators is a unit. -/
theorem isUnit_prefixProd (hb : IsUnit b) {N p : ℕ} (hp : p ≤ N - 1) :
    IsUnit (prefixProd a b N p) := by
  induction p with
  | zero => exact isUnit_one
  | succ p ih =>
    rw [prefixProd_succ, genN_of_lt a b (show p < N - 1 by omega)]
    exact (ih (by omega)).mul (isUnit_T a b hb _)

/-- **The shift is conjugate to the tower map.** In the Hecke algebra on `1 + m` strands, the
product `c = T_0 T_1 ⋯ T_{m-1}` of all the generators satisfies `c * incl h = shift h * c` for
every element `h` of the Hecke algebra on `m` strands. -/
theorem prefixProd_mul_incl (m : ℕ) (h : HeckeAlgebraB R a b m) :
    prefixProd a b (1 + m) m * incl a b (Nat.le_add_left m 1) h =
      shift a b 1 h * prefixProd a b (1 + m) m := by
  induction h using HeckeAlgebraB.induction_on with
  | scalar r =>
    rw [AlgHom.commutes, AlgHom.commutes]
    exact (Algebra.commutes r _).symm
  | gen i =>
    have hi := i.isLt
    have e1 : T a b (Fin.castLE (Nat.sub_le_sub_right (Nat.le_add_left m 1) 1) i) =
        genN a b (1 + m) i.val := (genN_of_lt a b (by omega)).symm
    have e2 : T a b (shiftIdx 1 i) = genN a b (1 + m) (i.val + 1) := by
      rw [genN_of_lt a b (by omega)]
      congr 1
      exact Fin.ext (by simp [Nat.add_comm])
    rw [incl_T, shift_T, e1, e2]
    exact prefixProd_mul_genN a b (by omega) (by omega)
  | add x y hx hy => rw [map_add, map_add, mul_add, add_mul, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, ← mul_assoc, hx, mul_assoc, hy, mul_assoc]

end HeckeAlgebraB
