/-
The anti-automorphism of the Hecke algebra that reverses words.
-/
import Canon.Lemmas.Hecke.Seminormal.Shift
import Mathlib.Algebra.Algebra.Opposite

/-!
# Reversal of words in the Hecke algebra

The quadratic, braid and commutation relations read the same backwards, so the Hecke algebra has
an anti-automorphism that fixes every generator.  It commutes with the maps that add strands
before or after.

## Main definitions

* `HeckeAlgebraB.rev`: the anti-automorphism, as a linear map.
-/

namespace HeckeAlgebraB

open MulOpposite

variable {R : Type*} [CommRing R] (a b : R) {n : ℕ}

/-- The algebra map to the opposite algebra that fixes the generators. -/
noncomputable def revHom : HeckeAlgebraB R a b n →ₐ[R] (HeckeAlgebraB R a b n)ᵐᵒᵖ :=
  lift a b (fun i => op (T a b i))
    (fun i => by
      rw [← op_mul, T_mul_self, op_add, op_smul]
      rfl)
    (fun i j h => by
      rw [← op_mul, ← op_mul, ← op_mul, ← op_mul, ← mul_assoc, ← mul_assoc, T_braid a b i j h])
    (fun i j h => by rw [← op_mul, ← op_mul, T_comm a b i j h])

/-- The anti-automorphism that fixes the generators. -/
noncomputable def rev : HeckeAlgebraB R a b n →ₗ[R] HeckeAlgebraB R a b n :=
  (opLinearEquiv R).symm.toLinearMap ∘ₗ (revHom a b).toLinearMap

/-- The anti-automorphism is the map to the opposite algebra. -/
theorem rev_apply (x : HeckeAlgebraB R a b n) : rev a b x = unop (revHom a b x) :=
  rfl

/-- Generators are fixed. -/
theorem rev_T (i : Fin (n - 1)) : rev a b (T a b i) = T a b i := by
  rw [rev_apply, revHom, lift_T, unop_op]

/-- The unit is fixed. -/
theorem rev_one : rev a b (1 : HeckeAlgebraB R a b n) = 1 := by
  rw [rev_apply, map_one, unop_one]

/-- Scalars are fixed. -/
theorem rev_algebraMap (r : R) :
    rev a b (algebraMap R (HeckeAlgebraB R a b n) r) = algebraMap R _ r := by
  rw [rev_apply, AlgHom.commutes]
  rfl

/-- Products are reversed. -/
theorem rev_mul (x y : HeckeAlgebraB R a b n) : rev a b (x * y) = rev a b y * rev a b x := by
  rw [rev_apply, map_mul, unop_mul]
  rfl

/-- Reversing twice gives the element back. -/
theorem rev_rev (x : HeckeAlgebraB R a b n) : rev a b (rev a b x) = x := by
  induction x using induction_on with
  | scalar r => rw [rev_algebraMap, rev_algebraMap]
  | gen i => rw [rev_T, rev_T]
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | mul x y hx hy => rw [rev_mul, rev_mul, hx, hy]

/-- Reversal commutes with adding strands after. -/
theorem rev_incl {m : ℕ} (h : m ≤ n) (x : HeckeAlgebraB R a b m) :
    rev a b (incl a b h x) = incl a b h (rev a b x) := by
  induction x using induction_on with
  | scalar r => rw [AlgHom.commutes, rev_algebraMap, rev_algebraMap, AlgHom.commutes]
  | gen i => rw [incl_T, rev_T, rev_T, incl_T]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, rev_mul, rev_mul, map_mul, hx, hy]

/-- Reversal commutes with adding strands before. -/
theorem rev_shift (k : ℕ) {l : ℕ} (x : HeckeAlgebraB R a b l) :
    rev a b (shift a b k x) = shift a b k (rev a b x) := by
  induction x using induction_on with
  | scalar r => rw [AlgHom.commutes, rev_algebraMap, rev_algebraMap, AlgHom.commutes]
  | gen i => rw [shift_T, rev_T, rev_T, shift_T]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | mul x y hx hy => rw [map_mul, rev_mul, rev_mul, map_mul, hx, hy]

end HeckeAlgebraB
