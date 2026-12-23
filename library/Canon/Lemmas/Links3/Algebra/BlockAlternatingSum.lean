/-
Alternating sums over the permutations of blocks of variables.
-/
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.GroupTheory.Perm.Sign

/-!
# Alternating sums over the permutations of blocks of variables

The variables of a polynomial come in blocks, the block `k` with the variables `x_(k,0), …,
x_(k,n_k-1)`.  The product of the symmetric groups permutes the variables inside the blocks.

## Main definitions

* `Published3.blockAlternatingSum R n`: the alternating sum `∑ sgn(w) w p` over this group.
* `Published3.staircase n`: the exponent `n_k - 1 - a` of the variable `x_(k,a)`.

## Main results

* `Published3.coeff_staircase_blockAlternatingSum`, `Published3.coeff_mul_blockAlternatingSum`: the
  coefficient of the staircase monomial in its own alternating sum and in a multiple of an
  alternating sum.
* `Published3.blockAlternatingSum_rename`, `Published3.blockAlternatingSum_mul`: the alternating sum
  changes by the sign under a permutation and is linear over the invariants.
-/

noncomputable section

open Equiv MvPolynomial

namespace Published3

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Type*) [CommRing R] (n : ι → ℕ)

/-- The alternating sum of a polynomial over the permutations of the variables inside the
blocks. -/
def blockAlternatingSum :
    MvPolynomial (Σ k, Fin (n k)) R →ₗ[R] MvPolynomial (Σ k, Fin (n k)) R :=
  ∑ w : ∀ k, Perm (Fin (n k)), (∏ k, Perm.sign (w k)) • (rename (sigmaCongrRight w)).toLinearMap

/-- The exponent of the staircase monomial: in a block of `m` variables the exponents are
`m - 1, …, 1, 0`. -/
def staircase : (Σ k, Fin (n k)) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (v.2.rev : ℕ)

variable {R n}

/-- The coefficients of the alternating sum. -/
theorem coeff_blockAlternatingSum (b : (Σ k, Fin (n k)) →₀ ℕ)
    (p : MvPolynomial (Σ k, Fin (n k)) R) :
    (blockAlternatingSum R n p).coeff b = ∑ w : ∀ k, Perm (Fin (n k)),
      (∏ k, Perm.sign (w k)) • p.coeff (b.equivMapDomain (sigmaCongrRight w).symm) := by
  rw [blockAlternatingSum, LinearMap.sum_apply, coeff_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [LinearMap.smul_apply, AlgHom.toLinearMap_apply, Units.smul_def, Units.smul_def, coeff_smul,
    ← coeff_rename_mapDomain _ (sigmaCongrRight w).injective p,
    ← Finsupp.equivMapDomain_eq_mapDomain, ← Finsupp.equivMapDomain_trans, symm_trans_self,
    Finsupp.equivMapDomain_refl]

/-- The coefficient of a monomial in which two variables of one block have the same exponent is
zero. -/
theorem coeff_blockAlternatingSum_eq_zero {b : (Σ k, Fin (n k)) →₀ ℕ} {k : ι} {i j : Fin (n k)}
    (hij : i ≠ j) (hb : b ⟨k, i⟩ = b ⟨k, j⟩) (p : MvPolynomial (Σ k, Fin (n k)) R) :
    (blockAlternatingSum R n p).coeff b = 0 := by
  rw [coeff_blockAlternatingSum]
  let τ : ∀ k, Perm (Fin (n k)) := Pi.mulSingle k (swap i j)
  have hτ : ∏ l, Perm.sign (τ l) = -1 := by
    rw [Finset.prod_eq_single k (fun l _ hl => by simp [τ, Pi.mulSingle_eq_of_ne hl]) (by simp)]
    simp [τ, Perm.sign_swap hij]
  refine Finset.sum_involution (fun w _ => τ * w) (fun w _ => ?_) (fun w _ _ h => ?_)
    (fun _ _ => Finset.mem_univ _) fun w _ => ?_
  · have h1 : b.equivMapDomain (sigmaCongrRight (τ * w)).symm =
        b.equivMapDomain (sigmaCongrRight w).symm := by
      ext ⟨l, a⟩
      change b ⟨l, (τ l * w l) a⟩ = b ⟨l, w l a⟩
      rcases eq_or_ne l k with rfl | hl
      · simp only [τ, Pi.mulSingle_eq_same, Perm.mul_apply, swap_apply_def]
        split_ifs with h h'
        · rw [h, hb]
        · rw [h', hb]
        · rfl
      · rw [show τ l = 1 from Pi.mulSingle_eq_of_ne hl _, one_mul]
    rw [h1]
    simp [Finset.prod_mul_distrib, hτ]
  · have h1 := congrFun (mul_eq_right.1 h) k
    exact hij (swap_eq_one_iff.1
      ((Pi.mulSingle_eq_same (M := fun k => Perm (Fin (n k))) k _).symm.trans h1))
  · rw [← mul_assoc, ← Pi.mulSingle_mul, swap_mul_self, Pi.mulSingle_one, one_mul]

omit [DecidableEq ι] in
/-- An exponent below the staircase in which the exponents of each block are different is the
staircase. -/
theorem eq_staircase {b : (Σ k, Fin (n k)) →₀ ℕ} (hb : b ≤ staircase n)
    (hinj : ∀ k, Function.Injective fun i => b ⟨k, i⟩) : b = staircase n := by
  have key (k : ι) (a : ℕ) : ∀ h : a < n k, b ⟨k, Fin.rev ⟨a, h⟩⟩ = a := by
    induction a using Nat.strong_induction_on with
    | _ a ih =>
      intro h
      have h1 : b ⟨k, Fin.rev ⟨a, h⟩⟩ ≤ a := (hb _).trans_eq (by
        simp only [staircase, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.rev_rev])
      by_contra hne
      have h2 := lt_of_le_of_ne h1 hne
      have h3 := hinj k (ih _ h2 (h2.trans h))
      exact hne (by simpa using congrArg Fin.val (Fin.rev_injective h3))
  ext ⟨k, i⟩
  change _ = (i.rev : ℕ)
  simpa only [Fin.eta, Fin.rev_rev] using key k i.rev i.rev.2

variable (R n) in
/-- The coefficient of the staircase monomial in its own alternating sum is `1`. -/
theorem coeff_staircase_blockAlternatingSum :
    (blockAlternatingSum R n (monomial (staircase n) 1)).coeff (staircase n) = 1 := by
  refine (coeff_blockAlternatingSum _ _).trans ?_
  rw [Finset.sum_eq_single 1 (fun w _ hw => ?_) (by simp)]
  · have h : (sigmaCongrRight (1 : ∀ k, Perm (Fin (n k)))).symm = Equiv.refl _ := rfl
    rw [h, Finsupp.equivMapDomain_refl]
    simp
  · rw [coeff_monomial, if_neg, smul_zero]
    refine fun h => hw (funext fun k => Equiv.ext fun a => ?_)
    have h1 := DFunLike.congr_fun h (⟨k, a⟩ : Σ k, Fin (n k))
    change (a.rev : ℕ) = (w k a).rev at h1
    exact (Fin.rev_injective (Fin.ext h1)).symm

/-- The coefficient of the staircase monomial in a multiple of an alternating sum sees only the
constant term of the other factor. -/
theorem coeff_mul_blockAlternatingSum (q p : MvPolynomial (Σ k, Fin (n k)) R) :
    (q * blockAlternatingSum R n p).coeff (staircase n) =
      constantCoeff q * (blockAlternatingSum R n p).coeff (staircase n) := by
  rw [coeff_mul]
  refine Finset.sum_eq_single (0, staircase n) (fun x hx hne => ?_) (fun h => (h (by simp)).elim)
  have hx' := Finset.mem_antidiagonal.1 hx
  by_cases h : ∀ k, Function.Injective fun i => x.2 ⟨k, i⟩
  · have h2 := eq_staircase (hx' ▸ self_le_add_left _ _) h
    exact (hne (Prod.ext (by simpa [h2] using hx') h2)).elim
  · simp only [Function.Injective, not_forall] at h
    obtain ⟨k, i, j, hb, hij⟩ := h
    rw [coeff_blockAlternatingSum_eq_zero hij hb, mul_zero]

/-- A permutation inside the blocks multiplies the alternating sum by its sign. -/
theorem blockAlternatingSum_rename (w : ∀ k, Perm (Fin (n k)))
    (p : MvPolynomial (Σ k, Fin (n k)) R) :
    blockAlternatingSum R n (rename (sigmaCongrRight w) p) =
      (∏ k, Perm.sign (w k)) • blockAlternatingSum R n p := by
  simp only [blockAlternatingSum, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
    AlgHom.toLinearMap_apply, rename_rename, smul_smul]
  refine Fintype.sum_equiv (Equiv.mulRight w) _ _ fun u => ?_
  have h1 : (∏ k, Perm.sign (w k)) * (∏ k, Perm.sign ((Equiv.mulRight w) u k)) =
      ∏ k, Perm.sign (u k) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    change Perm.sign (w k) * Perm.sign (u k * w k) = _
    rw [Perm.sign_mul, mul_left_comm, Int.units_mul_self, mul_one]
  rw [h1]
  rfl

/-- The alternating sum is linear over the polynomials that are invariant under the permutations
inside the blocks. -/
theorem blockAlternatingSum_mul {f : MvPolynomial (Σ k, Fin (n k)) R}
    (hf : ∀ w : ∀ k, Perm (Fin (n k)), rename (sigmaCongrRight w) f = f)
    (p : MvPolynomial (Σ k, Fin (n k)) R) :
    blockAlternatingSum R n (f * p) = f * blockAlternatingSum R n p := by
  simp [blockAlternatingSum, hf, Finset.mul_sum, Units.smul_def, mul_left_comm]

end Published3
