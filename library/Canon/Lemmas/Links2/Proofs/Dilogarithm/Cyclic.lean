/-
The products and matrices of the cyclic dilogarithm in the proofs and the official ones.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Symmetry
import Canon.Published2.CyclicDilogarithm.Power
import Canon.Published2.CyclicDilogarithm.WeilMatrix

/-!
# Products and matrices of the cyclic dilogarithm

The proofs about the matrix quantum dilogarithm use two products over the residues modulo `N` and
the matrices `T` and `T⁻¹` of a projective representation of `SL(2, ℤ)`. Here they are compared with
the official ones, for every `N > 0`. The root of unity is `ζ = exp (2πi / N)`.

## Main results

* `Published2.Links.CyclicDilogarithm.weightedProd_eq`, `coweightedProd_eq`: the two products are
  the official `N`-th power of the cyclic dilogarithm, at `ζ` and at `ζ⁻¹`.
* `Published2.Links.CyclicDilogarithm.powerFull_eq`: the second product and the `N`-th power of the
  variant of the cyclic dilogarithm.
* `Published2.Links.CyclicDilogarithm.kerT_eq`, `kerTInv_eq`: the matrices of the proofs are the
  official matrix `T` and its inverse, up to the sign `(-1) ^ (N / 2)`.
-/

noncomputable section

open Finset QuantumHyperbolic SpineCalculus.Dilogarithm
open scoped ComplexConjugate

namespace Published2.Links.CyclicDilogarithm

open Published2.CyclicDilogarithm

variable {N : ℕ} [NeZero N]

/-- A product over the residues as one over their representatives. -/
private theorem prod_zmod_eq (f : ZMod N → ℂ) (hf : f 0 = 1) :
    ∏ a, f a = ∏ k ∈ Ico 1 N, f (k : ZMod N) := by
  rw [← mul_prod_erase univ _ (mem_univ (0 : ZMod N)), hf, one_mul]
  refine (prod_bij (fun (j : ℕ) _ => (j : ZMod N)) ?_ ?_ ?_ fun _ _ => rfl).symm
  · intro j hj
    rw [mem_Ico] at hj
    refine mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hj.1 h) (by omega)
  · intro j hj k hk h
    rw [mem_Ico] at hj hk
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt, hj.2, hk.2] using congrArg ZMod.val h
  · intro a ha
    exact ⟨a.val, mem_Ico.2 ⟨Nat.pos_of_ne_zero fun e =>
      (mem_erase.1 ha).1 ((ZMod.val_eq_zero a).1 e), a.val_lt⟩, ZMod.natCast_zmod_val a⟩

/-- **The weighted product is the power of the cyclic dilogarithm** `D_N(x; ζ)`. -/
theorem weightedProd_eq (x : ℂ) : weightedProd N x = power N x (ZMod.stdAddChar (1 : ZMod N)) := by
  rw [weightedProd, prod_zmod_eq _ (by simp), power]
  refine prod_congr rfl fun k hk => ?_
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_Ico.1 hk).2, mul_comm x]
  exact congrArg (fun z => (1 - z * x) ^ k) (chi_natCast k)

/-- **The opposite weighted product** is the power of the cyclic dilogarithm `D_N(x; ζ⁻¹)` at the
inverse root of unity. -/
theorem coweightedProd_eq (x : ℂ) :
    coweightedProd N x = power N x (ZMod.stdAddChar (1 : ZMod N))⁻¹ := by
  rw [coweightedProd, ← Equiv.prod_comp (Equiv.neg (ZMod N))]
  simp only [Equiv.neg_apply, neg_neg, AddChar.map_neg_eq_inv]
  rw [prod_zmod_eq _ (by simp), power]
  refine prod_congr rfl fun k hk => ?_
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_Ico.1 hk).2, mul_comm x, inv_pow]
  exact congrArg (fun z => (1 - z⁻¹ * x) ^ k) (chi_natCast k)

/-- The power of the variant `D̸_N(x; ζ⁻¹)` of the cyclic dilogarithm has one factor more than the
opposite weighted product of the proofs, that of the residue `0`. -/
theorem powerFull_eq (x : ℂ) :
    powerFull N x (ZMod.stdAddChar (1 : ZMod N))⁻¹ = (1 - x) ^ N * coweightedProd N x := by
  rw [coweightedProd_eq, powerFull, power, ← Ico_insert_right NeZero.one_le,
    prod_insert right_notMem_Ico, inv_pow, chi_pow_card, inv_one, mul_one]
  simp only [mul_comm x]

/-- The function `g` of the proofs is the cyclic dilogarithm. -/
theorem dilogG_eq (x : ℂ) :
    dilogG N x = Complex.cyclicDilog N x (ZMod.stdAddChar (1 : ZMod N)) :=
  prod_congr rfl fun k _ => by
    rw [mul_comm x]
    exact congrArg (fun z => (1 - z * x) ^ ((k : ℂ) / N)) (chi_natCast k)

/-- The modulus of `g (1)` is the square root of `N`. -/
theorem norm_dilogG_one : ‖dilogG N 1‖ = √N := by
  have h1 : ‖coweightedProd N 1‖ = ‖weightedProd N 1‖ := by
    rw [coweightedProd, weightedProd, ← Equiv.prod_comp (Equiv.neg (ZMod N)), norm_prod, norm_prod]
    refine prod_congr rfl fun a _ => ?_
    rw [Equiv.neg_apply, neg_neg, norm_pow, norm_pow, AddChar.map_neg_eq_conj, ← Complex.norm_conj]
    simp
  have h2 : (‖dilogG N 1‖ ^ 2) ^ N = (N : ℝ) ^ N := by
    have h := congrArg norm (weightedProd_mul_coweightedProd (N := N) 1)
    rw [norm_mul, h1, ← dilogG_pow] at h
    simpa [← pow_two, pow_right_comm] using h
  rw [← (pow_left_inj₀ (sq_nonneg _) N.cast_nonneg (NeZero.ne N)).1 h2,
    Real.sqrt_sq (norm_nonneg _)]

/-- **The matrix `T`** of the proofs is the official one up to a sign. -/
theorem kerT_eq : kerT N = ((-1 : ℂ) ^ (N / 2)) • matrixT N := by
  ext m n
  rw [kerT, Matrix.of_apply, Matrix.smul_apply, matrixT, ← dilogG_eq, norm_dilogG_one, smul_eq_mul,
    mul_ite, mul_zero, nu, mul_div_assoc, mul_assoc]
  rfl

/-- **The inverse of the matrix `T`** of the proofs is that of the official one up to a sign. -/
theorem kerTInv_eq : kerTInv N = ((-1 : ℂ) ^ (N / 2)) • (matrixT N)⁻¹ := by
  have h : matrixT N * ((-1 : ℂ) ^ (N / 2) • kerTInv N) = 1 := by
    rw [Matrix.mul_smul, ← Matrix.smul_mul, ← kerT_eq]
    ext m n
    rw [Matrix.mul_apply, sum_kerT, kerTInv, Matrix.of_apply, Matrix.one_apply, neg_sq]
    simp only [neg_add_eq_zero]
    split_ifs
    · rw [mul_mul_mul_comm, mul_inv_cancel₀ nu_ne_zero, one_mul, ← AddChar.map_add_eq_mul,
        add_neg_cancel, AddChar.map_zero_eq_one]
    · rw [mul_zero]
  rw [Matrix.inv_eq_right_inv h, smul_smul, ← mul_pow]
  simp

end Published2.Links.CyclicDilogarithm

end
