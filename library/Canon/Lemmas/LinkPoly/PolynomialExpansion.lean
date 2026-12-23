/-
Expanding a product of polynomials in several variables.
-/
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monomial
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Expanding a product of polynomials, one in each of several variables

Let `p i` be polynomials, one for each `i` in a finite type, and let `f` be a function of the
exponent vectors `m : ι → ℕ`.  The sum over all `m` of the product of the coefficients of
`X ^ (m i)` in `p i` times `f m` is what becomes of the product of the `p i`, each in a variable
of its own, when every monomial is replaced by the value of `f` at its exponents.  This is how a
bracket is extended from cables of a diagram to polynomials in the components.  The lemmas here
are about this sum alone: it is linear in each polynomial, it sends monomials to the values of
`f`, and for a product of powers it is the product of the values of the polynomials.
-/

open Polynomial

namespace LinkPoly

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- In the expansion of a product of polynomials, one in each of finitely many variables, the
exponents may be taken from any finite sets that contain the supports: the additional terms have
a vanishing coefficient. -/
theorem sum_piFinset_prod_coeff_mul_of_subset (p : ι → R[X]) (f : (ι → ℕ) → R)
    (s : ι → Finset ℕ) (hs : ∀ i, (p i).support ⊆ s i) :
    ∑ m ∈ Fintype.piFinset s, (∏ i, (p i).coeff (m i)) * f m =
      ∑ m ∈ Fintype.piFinset fun i => (p i).support, (∏ i, (p i).coeff (m i)) * f m := by
  symm
  apply Finset.sum_subset
  · intro m hm
    rw [Fintype.mem_piFinset] at hm ⊢
    exact fun i => hs i (hm i)
  · intro m _ hm
    rw [Fintype.mem_piFinset, not_forall] at hm
    obtain ⟨i, hi⟩ := hm
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (notMem_support_iff.mp hi), zero_mul]

/-- The expansion of a product of polynomials in several variables, applied to a function of the
exponents that is itself a product of powers, is the product of the values of the polynomials. -/
theorem sum_piFinset_prod_coeff_mul_prod_pow (p : ι → R[X]) (g : ι → R) :
    ∑ m ∈ Fintype.piFinset fun i => (p i).support, (∏ i, (p i).coeff (m i)) * ∏ i, g i ^ m i =
      ∏ i, (p i).eval (g i) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Finset.prod_univ_sum (fun i => (p i).support) (fun i k => (p i).coeff k * g i ^ k)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [eval_eq_sum, Polynomial.sum]

/-- The expansion of a family of monomials has a single term. -/
theorem sum_piFinset_prod_coeff_mul_monomial [Nontrivial R] (k : ι → ℕ) (f : (ι → ℕ) → R) :
    ∑ m ∈ Fintype.piFinset fun i => ((X : R[X]) ^ k i).support,
        (∏ i, ((X : R[X]) ^ k i).coeff (m i)) * f m = f k := by
  have h : (Fintype.piFinset fun i => ((X : R[X]) ^ k i).support) = {k} := by
    ext m
    simp only [Fintype.mem_piFinset, Finset.mem_singleton, support_X_pow, funext_iff]
  rw [h, Finset.sum_singleton]
  simp

/-- With a single variable, the expansion is the sum over the exponents of the polynomial. -/
theorem sum_piFinset_prod_coeff_mul_of_unique [Unique ι] (p : ι → R[X]) (f : (ι → ℕ) → R) :
    ∑ m ∈ Fintype.piFinset fun i => (p i).support, (∏ i, (p i).coeff (m i)) * f m =
      ∑ k ∈ (p default).support, (p default).coeff k * f fun _ => k := by
  refine Finset.sum_bij (fun m _ => m default) ?_ ?_ ?_ ?_
  · intro m hm
    exact (Fintype.mem_piFinset.mp hm) default
  · intro m _ m' _ h
    funext i
    rw [Unique.eq_default i]
    exact h
  · intro k hk
    refine ⟨fun _ => k, ?_, rfl⟩
    rw [Fintype.mem_piFinset]
    intro i
    rw [Unique.eq_default i]
    exact hk
  · intro m _
    rw [Fintype.prod_unique]
    congr 1
    congr 1
    funext i
    rw [Unique.eq_default i]

/-- The expansion of a product of polynomials in several variables is additive in each of the
polynomials. -/
theorem sum_piFinset_prod_coeff_mul_update_add (p : ι → R[X]) (f : (ι → ℕ) → R) (j : ι)
    (a b : R[X]) :
    ∑ m ∈ Fintype.piFinset fun i => (Function.update p j (a + b) i).support,
        (∏ i, (Function.update p j (a + b) i).coeff (m i)) * f m =
      ∑ m ∈ Fintype.piFinset fun i => (Function.update p j a i).support,
          (∏ i, (Function.update p j a i).coeff (m i)) * f m +
        ∑ m ∈ Fintype.piFinset fun i => (Function.update p j b i).support,
          (∏ i, (Function.update p j b i).coeff (m i)) * f m := by
  classical
  set s : ι → Finset ℕ := fun i =>
    (Function.update p j (a + b) i).support ∪ (Function.update p j a i).support ∪
      (Function.update p j b i).support with hs
  rw [← sum_piFinset_prod_coeff_mul_of_subset (Function.update p j (a + b)) f s
      (fun i => by rw [hs]; intro x hx; simp only [Finset.mem_union]; tauto),
    ← sum_piFinset_prod_coeff_mul_of_subset (Function.update p j a) f s
      (fun i => by rw [hs]; intro x hx; simp only [Finset.mem_union]; tauto),
    ← sum_piFinset_prod_coeff_mul_of_subset (Function.update p j b) f s
      (fun i => by rw [hs]; intro x hx; simp only [Finset.mem_union]; tauto),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← add_mul]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => (Function.update p j a i).coeff (m i))
      (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => (Function.update p j b i).coeff (m i))
      (Finset.mem_univ j)]
  simp only [Function.update_self, coeff_add]
  have h : ∀ c : R[X], ∏ i ∈ Finset.univ.erase j, (Function.update p j c i).coeff (m i) =
      ∏ i ∈ Finset.univ.erase j, (p i).coeff (m i) := by
    intro c
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h, h, h, add_mul]

/-- The expansion of a product of polynomials in several variables is homogeneous in each of the
polynomials. -/
theorem sum_piFinset_prod_coeff_mul_update_smul (p : ι → R[X]) (f : (ι → ℕ) → R) (j : ι)
    (c : R) (a : R[X]) :
    ∑ m ∈ Fintype.piFinset fun i => (Function.update p j (c • a) i).support,
        (∏ i, (Function.update p j (c • a) i).coeff (m i)) * f m =
      c * ∑ m ∈ Fintype.piFinset fun i => (Function.update p j a i).support,
          (∏ i, (Function.update p j a i).coeff (m i)) * f m := by
  classical
  set s : ι → Finset ℕ := fun i =>
    (Function.update p j (c • a) i).support ∪ (Function.update p j a i).support with hs
  rw [← sum_piFinset_prod_coeff_mul_of_subset (Function.update p j (c • a)) f s
      (fun i => by rw [hs]; exact Finset.subset_union_left),
    ← sum_piFinset_prod_coeff_mul_of_subset (Function.update p j a) f s
      (fun i => by rw [hs]; exact Finset.subset_union_right),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_assoc]
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun i => (Function.update p j a i).coeff (m i))
      (Finset.mem_univ j)]
  simp only [Function.update_self, coeff_smul, smul_eq_mul]
  have h : ∀ c : R[X], ∏ i ∈ Finset.univ.erase j, (Function.update p j c i).coeff (m i) =
      ∏ i ∈ Finset.univ.erase j, (p i).coeff (m i) := by
    intro c
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h, h, mul_assoc]

/-- A ring homomorphism carries the expansion of a product of polynomials to the expansion of the
images of the polynomials. -/
theorem map_sum_piFinset_prod_coeff_mul {S : Type*} [CommRing S] (φ : R →+* S) (p : ι → R[X])
    (f : (ι → ℕ) → R) :
    φ (∑ m ∈ Fintype.piFinset fun i => (p i).support, (∏ i, (p i).coeff (m i)) * f m) =
      ∑ m ∈ Fintype.piFinset fun i => ((p i).map φ).support,
        (∏ i, ((p i).map φ).coeff (m i)) * φ (f m) := by
  rw [← sum_piFinset_prod_coeff_mul_of_subset (fun i => (p i).map φ) (fun m => φ (f m))
    (fun i => (p i).support) (fun i => support_map_subset φ (p i)), map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [map_mul, map_prod, coeff_map]

end LinkPoly
