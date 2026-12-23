/-
The Shapovalov norm of the extremal vectors of an integrable highest weight module.
-/
import Canon.Lemmas.Crystal.ExtremalWord
import Canon.Lemmas.QuantumGroup.Shapovalov

/-!
# The norm of an extremal vector

At the head `x` of a string of `i` of length `m` one has
`⟨F_i^k x, F_i^k x⟩ = q_i^(k (m - k)) [k]! [m]! / [m - k]! ⟨x, x⟩` for `k ≤ m`. So the bottom
`F_i^(m) x` of the string has the norm of its head, and all extremal vectors have norm `1`.

## Main results

* `FloerLinks.Webster.shapovalov_opF_pow`: the norms along a string.
* `FloerLinks.Webster.shapovalov_extremalVector`: extremal vectors have norm `1`.
-/

namespace FloerLinks.Webster

open QuantumGroup QuantumGroup.IntegrableModule QuantumGroup.IntegrableModule.RootForm

variable {I : Type*} (C : CartanDatum I) (n : I → ℕ)

/-- The norms along the string of `i` through a vector `x` killed by `E_i` of weight `m`. -/
theorem shapovalov_opF_pow (i : I) {x : IntegrableModule.RootForm C n} {m : ℤ}
    (hE : opE C n i x = 0)
    (hx : opK C n i x = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ m :
      (RatFunc ℚ)ˣ) : RatFunc ℚ) • x) (k : ℕ) :
    Carrier.shapovalov C n ((opF C n i ^ k) x) ((opF C n i ^ k) x) =
      (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^ (k * (m - k)) :
          (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        (qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) k *
          ∏ s ∈ Finset.range k,
            qInt (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) (m - s)) *
        Carrier.shapovalov C n x x := by
  induction k with
  | zero => simp [qFactorial]
  | succ k ih =>
    set v := Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i with hv
    have h1 : (opF C n i ^ (k + 1)) x = opF C n i ((opF C n i ^ k) x) := by
      rw [pow_succ', Module.End.mul_apply]
    have h2 := shapovalov_opF C n i ((opF C n i ^ k) x) ((opF C n i ^ (k + 1)) x)
    rw [← h1] at h2
    have hvX : ((RatFunc.X : RatFunc ℚ) ^ C.d i) = (v : RatFunc ℚ) := by
      rw [hv, Units.val_pow_eq_pow_val, Units.val_mk0]
    rw [h2, Crystal.raise_pow_lower_succ (opK_opF_of_eigen C n i)
      (fun _ _ hy => opE_opF_sub C n i hy) hx k, hE, map_zero, zero_add, (opK C n i).map_smul,
      Crystal.weight_pow_lower (opK_opF_of_eigen C n i) hx k, smul_smul, smul_smul, map_smul,
      smul_eq_mul, ih, qFactorial_succ, Finset.prod_range_succ, hvX, ← Units.val_inv_eq_inv_val,
      ← hv]
    have hexp : ((v⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) * ((v ^ (m - 2 * k) : (RatFunc ℚ)ˣ) :
        RatFunc ℚ) * ((v ^ (k * (m - k)) : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
        ((v ^ ((k + 1 : ℕ) * (m - (k + 1 : ℕ))) : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
      rw [← Units.val_mul, ← Units.val_mul, ← zpow_neg_one, ← zpow_add, ← zpow_add]
      congr 2
      push_cast
      ring
    rw [← hexp]
    ring

/-- The product `[m] [m - 1] ⋯ [1]` of quantum integers is `[m]!`. -/
theorem prod_qInt_sub (v : (RatFunc ℚ)ˣ) (m : ℕ) :
    ∏ s ∈ Finset.range m, qInt v ((m : ℤ) - s) = qFactorial v m := by
  rw [qFactorial, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun s hs => ?_
  have := Finset.mem_range.1 hs
  congr 1
  omega

/-- At the bottom of a string of length `m` the plain power has the norm `([m]!)²` times that
of the head. -/
theorem shapovalov_opF_pow_top (i : I) {x : IntegrableModule.RootForm C n} (m : ℕ)
    (hE : opE C n i x = 0)
    (hx : opK C n i x = (((Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) ^
      (m : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) • x) :
    Carrier.shapovalov C n ((opF C n i ^ m) x) ((opF C n i ^ m) x) =
      qFactorial (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i) m ^ 2 *
        Carrier.shapovalov C n x x := by
  rw [shapovalov_opF_pow C n i hE hx, sub_self, mul_zero, zpow_zero, Units.val_one, one_mul,
    prod_qInt_sub, sq]

variable [Fintype I] [DecidableEq I]

/-- The extremal vectors have norm `1`. -/
theorem shapovalov_extremalVector (hC : C.IsFiniteType) {l : List I} (hl : C.IsReducedWord l) :
    Carrier.shapovalov C n (extremalVector C n l) (extremalVector C n l) = 1 := by
  induction l with
  | nil => exact shapovalov_vector C n
  | cons i l ih =>
    have hl' := CartanDatum.IsReducedWord.of_append_right (u := [i]) C hl
    obtain ⟨ν, hmem, hwt, hS⟩ := prod_braidOp_extremalVector C n hC hl'
    have hr : C.IsReducedWord (l.reverse ++ [i]) := by
      have h := CartanDatum.IsReducedWord.reverse C hl
      rwa [List.reverse_cons] at h
    obtain ⟨hE, N, hN, -, -, -⟩ :=
      exists_dividedPower_opF_of_prod_map_braidOp_eq_vector C n hC hr hmem hS
    have hK := opK_of_mem_weightSpace_cartan C n i hmem
    rw [hN, ← Units.val_zpow_eq_zpow_val] at hK
    have hx : extremalVector C n (i :: l) =
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (opF C n i) N (extremalVector C n l) := by
      rw [← dividedPower_F_smul, ← Int.toNat_natCast N, ← hN, ← hwt i]
      rfl
    have hne := KBinomial.qFactorial_ne_zero (qUnit_pow_ne_one C i) N
    rw [hx, dividedPower_eq_inv_smul, LinearMap.smul_apply, shapovalov_smul_left,
      shapovalov_smul_right, shapovalov_opF_pow_top C n i N hE hK, ih hl', map_inv₀,
      LusztigAlgebraB.ratFuncBar_qFactorial, mul_one, sq]
    field_simp

end FloerLinks.Webster
