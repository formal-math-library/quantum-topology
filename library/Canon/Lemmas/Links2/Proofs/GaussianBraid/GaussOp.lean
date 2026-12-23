import Canon.Lemmas.BraidRep.GaussRelations
import Canon.Lemmas.Metaplectic.GroupAlgebra
import Canon.Published2.GaussianBraid

/-!
# The Gaussian operators give the Gaussian representation

The proofs send a generator of the braid group to the Gaussian operator `∑ₖ χ (q k²) u ^ k`, where
`u` is a product of a shift and a clock on the functions on `(ℤ/p)ⁿ` and `χ` is a character of
`ℤ/p`.  For odd `p` and a primitive character this is the image of the generator in the official
Gaussian representation, multiplied by the square root of `p`.

## Main result

* `Published2.Links.GaussianBraid.gaussWord_eq_smul_representation`
-/

namespace Published2.Links.GaussianBraid

open BraidRep Braid.BraidGroup Published2.GaussianBraid

variable {p n : ℕ} (χ : AddChar (ZMod p) ℂ)

private theorem shiftClock_one_pow (i : Fin (n - 1)) (k : ℕ) :
    shiftClock χ i 1 ^ k = shiftClock χ i k := by
  rw [shiftClock, weyl_pow χ (by simp [Burau.hi_ne_lo]), shiftClock, one_smul, one_smul,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

/-- The operators of the generators have the order `p`. -/
theorem shiftClock_pow_self (i : Fin (n - 1)) : shiftClock χ i 1 ^ p = 1 := by
  rw [shiftClock_one_pow, ZMod.natCast_self, shiftClock_zero]

private theorem two_mul_inv (hp : Odd p) : (2 : ZMod p) * 2⁻¹ = 1 :=
  ZMod.coe_mul_inv_eq_one 2 (Nat.coprime_two_left.2 hp)

variable {χ}

/-- The operators of neighbouring generators commute up to the square of the value of the character
at `1 / 2`. -/
theorem shiftClock_next (hp : Odd p) (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    shiftClock χ i 1 * shiftClock χ j 1 = χ 2⁻¹ ^ 2 • (shiftClock χ j 1 * shiftClock χ i 1) := by
  rw [shiftClock_succ_mul χ i j h.symm, smul_smul, ← AddChar.map_nsmul_eq_pow,
    ← AddChar.map_add_eq_mul, nsmul_eq_mul, Nat.cast_two, two_mul_inv hp, mul_one, add_neg_cancel,
    AddChar.map_zero_eq_one, one_smul]

variable [NeZero p]

/-- The value of a primitive character at `1 / 2` is a root of unity of order `p`. -/
theorem isPrimitiveRoot_half (hp : Odd p) (hχ : χ.IsPrimitive) :
    IsPrimitiveRoot (χ 2⁻¹) (if Even p then 2 * p else p) := by
  rw [if_neg (Nat.not_even_iff_odd.2 hp)]
  refine ⟨by rw [← AddChar.map_nsmul_eq_pow]; simp, fun l hl => ?_⟩
  rw [← AddChar.map_nsmul_eq_pow, hχ.zmod_char_eq_one_iff, nsmul_eq_mul] at hl
  have h := congrArg (2 * ·) hl
  rw [← ZMod.natCast_eq_zero_iff]
  simpa [mul_left_comm (2 : ZMod p), two_mul_inv hp] using h

/-- The Gaussian operator of a generator is the quadratic sum of the powers of its operator. -/
theorem gaussOp_eq_quadraticSum (q : ZMod p) (i : Fin (n - 1)) :
    gaussOp χ q i = quadraticSum p (χ q) (shiftClock χ i 1) := by
  rw [gaussOp, quadraticSum, Metaplectic.sum_zmod_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [shiftClock_one_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_pow, mul_comm]

/-- **The Gaussian representation.**  For odd `p` and a primitive character the operator of a braid
word, `BraidRep.gaussWord`, is a power of the square root of `p` times the image of its braid in the
official representation, `Published2.GaussianBraid.representation`. -/
theorem gaussWord_eq_smul_representation (hp : Odd p) (hχ : χ.IsPrimitive)
    (w : List (Fin (n - 1) × Bool)) :
    gaussWord χ w = ((√p : ℝ) : ℂ) ^ w.length •
      (representation (isPrimitiveRoot_half hp hχ) (shiftClock_pow_self χ) (shiftClock_next hp)
        (fun i j h => shiftClock_comm χ i j h 1 1) (mk n (FreeGroup.mk w)) :
          Module.End ℂ ((Fin n → ZMod p) → ℂ)) := by
  have h0 : ((√p : ℝ) : ℂ) ≠ 0 := by simp [NeZero.ne p]
  rw [representation, lift_mk, FreeGroup.lift_mk]
  induction w with
  | nil => simp [gaussWord]
  | cons a w ih =>
    obtain ⟨i, b⟩ := a
    rw [gaussWord, ih, List.map_cons, List.prod_cons, Units.val_mul, List.length_cons, pow_succ',
      ← smul_mul_smul_comm, gaussOp_eq_quadraticSum]
    congr 1
    cases b
    · change _ = _ • _ • _
      rw [smul_inv_smul₀ h0, ← AddChar.map_neg_eq_inv]
      rfl
    · change _ = _ • _ • _
      rw [smul_inv_smul₀ h0]
      rfl

end Published2.Links.GaussianBraid
