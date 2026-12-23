import Canon.Lemmas.QuantumHyperbolic.BraidComplex.CrossingFactor
import Canon.StateIntegral.Dilogarithm

/-!
# The factors of a crossing and the cyclic dilogarithm

The proof that Kashaev's invariant is a quantum hyperbolic state sum uses the inverse products
`SpineCalculus.Dilogarithm.posFactor u n` of the factors `1 - u ζ ^ j`, where `1 ≤ j ≤ n` and
`ζ = exp (2πi / N)`.  They are the values of the official periodic product
`QuantumHyperbolic.omega` at `(u, 1, 1)`, and the quotients of the values of the official cyclic
dilogarithm `Complex.cyclicDilogFull` at `u` and at `u ζ ^ n`, up to a power of an `N`-th root of
`1 - u ^ N`.

## Main statements

* `Published2.Links.QuantumHyperbolic.posFactor_eq_omega`
* `Published2.Links.QuantumHyperbolic.posFactor_eq_cyclicDilogFull`
-/

open Finset QuantumHyperbolic SpineCalculus.Dilogarithm

namespace Published2.Links.QuantumHyperbolic

variable {N : ℕ} [NeZero N]

/-- The factor of a crossing is the official periodic product at `(u, 1, 1)`. -/
theorem posFactor_eq_omega (u : ℂ) (n : ZMod N) : posFactor u n = omega N u 1 1 n := by
  rw [omega_eq_pow_mul_posFactor, one_pow, one_mul]

variable (N) in
/-- The product of the principal `N`-th roots of the factors `1 - u ζ ^ k`, where `1 ≤ k ≤ N`. -/
noncomputable def rootProd (u : ℂ) : ℂ :=
  ∏ k ∈ range N, (1 - u * chi N 1 ^ (k + 1)) ^ ((1 : ℂ) / N)

/-- A product over the powers of the root of unity is one over the residues. -/
theorem prod_range_chi (f : ℂ → ℂ) :
    ∏ k ∈ range N, f (chi N 1 ^ (k + 1)) = ∏ a : ZMod N, f (chi N a) := by
  refine prod_bij (fun k _ => ((k + 1 : ℕ) : ZMod N)) (fun _ _ => mem_univ _)
    (fun i hi j hj h => ?_) (fun a _ => ⟨(a - 1).val, mem_range.2 (ZMod.val_lt _), by simp⟩)
    fun k _ => by rw [chi_natCast]
  rw [mem_range] at hi hj
  push_cast at h
  have := congrArg ZMod.val (add_right_cancel h)
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at this

/-- The product of the roots is an `N`-th root of `1 - u ^ N`. -/
theorem rootProd_pow (u : ℂ) : rootProd N u ^ N = 1 - u ^ N := by
  rw [rootProd, prod_range_chi fun z => (1 - u * z) ^ ((1 : ℂ) / N), ← prod_pow, ← prod_one_sub]
  simp only [one_div, Complex.cpow_nat_inv_pow _ (NeZero.ne N)]

/-- The product of the roots is the same for all multiples by roots of unity. -/
theorem rootProd_mul (u : ℂ) (a : ZMod N) : rootProd N (u * chi N a) = rootProd N u := by
  rw [rootProd, rootProd, prod_range_chi fun z => (1 - u * chi N a * z) ^ ((1 : ℂ) / N),
    prod_range_chi fun z => (1 - u * z) ^ ((1 : ℂ) / N)]
  exact Fintype.prod_equiv (Equiv.addLeft a) _ _ fun b => by
    rw [Equiv.coe_addLeft, AddChar.map_add_eq_mul, mul_assoc]

/-- The value of the cyclic dilogarithm at the next multiple by a root of unity. -/
theorem cyclicDilogFull_mul {u : ℂ} (hu : u ^ N ≠ 1) :
    Complex.cyclicDilogFull N (u * chi N 1) (chi N 1) * rootProd N u =
      Complex.cyclicDilogFull N u (chi N 1) * (1 - u * chi N 1) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hD (x : ℂ) : Complex.cyclicDilogFull N x (chi N 1) =
      ∏ k ∈ range N, (1 - x * chi N 1 ^ (k + 1)) ^ (((k + 1 : ℕ) : ℂ) / N) := by
    rw [Complex.cyclicDilogFull, range_eq_Ico, prod_Ico_add' (fun k : ℕ =>
      (1 - x * chi N 1 ^ k) ^ ((k : ℂ) / N)) 0 N 1]
    rfl
  have h := (prod_range_succ' (fun k : ℕ =>
    (1 - u * chi N 1 ^ (k + 1)) ^ ((k : ℂ) / N)) N).symm.trans (prod_range_succ _ _)
  simp only [Nat.cast_zero, zero_div, Complex.cpow_zero, mul_one, div_self hN, Complex.cpow_one,
    pow_succ _ N, chi_pow_card, one_mul] at h
  have h1 : Complex.cyclicDilogFull N (u * chi N 1) (chi N 1) =
      ∏ k ∈ range N, (1 - u * chi N 1 ^ (k + 1 + 1)) ^ (((k + 1 : ℕ) : ℂ) / N) := by
    rw [hD]
    refine prod_congr rfl fun k _ => ?_
    rw [pow_succ' _ (k + 1), mul_assoc]
  rw [h1, h, mul_right_comm, hD, rootProd, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun k _ => ?_
  have h0 : 1 - u * chi N 1 ^ (k + 1) ≠ 0 := by
    rw [← chi_natCast]
    exact one_sub_ne_zero hu _
  rw [← Complex.cpow_add _ _ h0, ← add_div, Nat.cast_succ]

/-- Off the `N`-th roots of unity the factor of a crossing is, up to a power of an `N`-th root of
`1 - u ^ N`, the quotient of two values of the official cyclic dilogarithm. -/
theorem posFactor_eq_cyclicDilogFull {u : ℂ} (hu : u ^ N ≠ 1) (n : ZMod N) :
    posFactor u n = Complex.cyclicDilogFull N u (chi N 1) /
      (Complex.cyclicDilogFull N (u * chi N n) (chi N 1) * rootProd N u ^ n.val) := by
  have h0 (k : ℕ) : 1 - u * chi N (k : ZMod N) ≠ 0 := one_sub_ne_zero hu _
  have hD : Complex.cyclicDilogFull N u (chi N 1) ≠ 0 := by
    refine prod_ne_zero_iff.2 fun k _ h => h0 k ?_
    rw [chi_natCast]
    exact (Complex.cpow_eq_zero_iff _ _).1 h |>.1
  have key (m : ℕ) : Complex.cyclicDilogFull N (u * chi N (m : ZMod N)) (chi N 1) *
      rootProd N u ^ m = Complex.cyclicDilogFull N u (chi N 1) *
        ∏ i ∈ range m, (1 - u * chi N ((i + 1 : ℕ) : ZMod N)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : (u * chi N (m : ZMod N)) ^ N ≠ 1 := by rwa [mul_pow, chi_pow_card, mul_one]
      have := cyclicDilogFull_mul hm
      rw [rootProd_mul] at this
      rw [prod_range_succ, ← mul_assoc, ← ih, Nat.cast_succ, AddChar.map_add_eq_mul, ← mul_assoc u,
        pow_succ]
      linear_combination rootProd N u ^ m * this
  have hn := key n.val
  rw [ZMod.natCast_zmod_val] at hn
  rw [hn, posFactor, div_mul_cancel_left₀ hD]

end Published2.Links.QuantumHyperbolic
