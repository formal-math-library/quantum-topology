/-
Fusion rings and fusion categories whose Frobenius–Perron dimension is an integer.
-/
import Canon.Lemmas.Grothendieck.BasedRing
import Canon.Lemmas.Grothendieck.Fusion
import Canon.Lemmas.PerronFrobenius.FusionRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Integer Frobenius–Perron dimension: squares of the dimensions, and odd dimension

Let `d i` be the Frobenius–Perron dimensions of the basis elements of a ring with a finite
`ℤ₊`-basis, and suppose that the sum `N` of their squares is an integer.  Every embedding `φ`
of the field of algebraic numbers into `ℂ` carries `d i` to a root of its minimal polynomial,
of absolute value at most `d i`; as the numbers `φ (d i) ^ 2` also add up to `N`, each of
them is `d i ^ 2`.  Hence:

* `ZPlusRingB.exists_int_FPdim_basis_sq`: each `d i ^ 2` is an integer (Etingof–Gelaki–
  Nikshych–Ostrik, Proposition 3.5.7 and Proposition 9.6.9 (i));
* `ZPlusRingB.exists_int_FPdim_mul_mul`: if `b m` occurs in `b j * b i` then `d j * d i * d m`
  is an integer (the grading of Proposition 3.5.7 and Proposition 9.6.9 (ii)): `φ (d i) = ± d i`
  and the signs are multiplicative along the structure constants;
* `ZPlusRingB.FusionRing.exists_int_FPdim_basis_of_odd`: in a fusion ring with `N` odd every
  `d i` is an integer (Corollary 9.6.10).  Here `φ (d i) = ± d i`, and comparing the two
  ways of summing `c j i m * φ (d i) * d j`, where `c` are the structure constants, shows that
  either `φ` fixes every `d i` or the sum of the `φ (d i) * d i` vanishes; in the second case
  `N` is twice the sum of the `d i ^ 2` with `φ (d i) = - d i`.

`TensorCat.GrothendieckRing.exists_int_perronEigenvalue_mk_sq`,
`TensorCat.GrothendieckRing.exists_int_perronEigenvalue_mk_mul_mul` and
`TensorCat.GrothendieckRing.exists_int_perronEigenvalue_mk_of_odd` are the three statements
for the simple objects of a fusion category.
-/

open Polynomial Module

namespace ZPlusRingB

section Conjugates

/-- A complex algebraic number that is fixed by every embedding of the field of algebraic
numbers into `ℂ` is rational. -/
theorem exists_ratCast_eq_of_forall_algHom (x : algebraicClosure ℚ ℂ)
    (h : ∀ φ : algebraicClosure ℚ ℂ →ₐ[ℚ] ℂ, φ x = x) : ∃ q : ℚ, (x : ℂ) = q := by
  have hx : IsIntegral ℚ (x : ℂ) := mem_algebraicClosure_iff'.mp x.2
  have hsep : IsSeparable ℚ (x : ℂ) :=
    PerfectField.separable_of_irreducible (minpoly.irreducible hx)
  have halg : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgebraic ℚ ℂ
  by_contra hne
  have hbot : (x : ℂ) ∉ (⊥ : Subalgebra ℚ ℂ) := by
    rintro ⟨q, hq⟩
    exact hne ⟨q, hq.symm⟩
  obtain ⟨y, hxy, hconj⟩ :=
    (notMem_iff_exists_ne_and_isConjRoot hsep (IsAlgClosed.splits _)).mp hbot
  have hy : aeval y (minpoly ℚ x) = 0 := by
    have h1 : minpoly ℚ (x : ℂ) = minpoly ℚ x :=
      minpoly.algebraMap_eq (algebraMap (algebraicClosure ℚ ℂ) ℂ).injective x
    rw [← h1]
    exact hconj.aeval_eq_zero
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun s => ⟨(halg.isAlgebraic s).isIntegral, IsAlgClosed.splits _⟩) hy
  exact hxy ((h φ).symm.trans hφ)

/-- An embedding of the field of algebraic numbers into `ℂ` carries a root of a polynomial
with integer coefficients to a root of it. -/
theorem aeval_algHom_eq_zero (φ : algebraicClosure ℚ ℂ →ₐ[ℚ] ℂ) (x : algebraicClosure ℚ ℂ)
    (p : ℤ[X]) (h : aeval (x : ℂ) p = 0) : aeval (φ x) p = 0 := by
  have h1 : aeval x p = 0 := by
    apply (algebraMap (algebraicClosure ℚ ℂ) ℂ).injective
    rw [map_zero, ← aeval_algebraMap_apply]
    exact h
  have h2 := Polynomial.aeval_algHom_apply (φ : algebraicClosure ℚ ℂ →+* ℂ).toIntAlgHom x p
  rw [h1, map_zero] at h2
  exact h2

/-- A real algebraic integer is a complex algebraic number. -/
theorem ofReal_mem_algebraicClosure {x : ℝ} (hx : IsIntegral ℤ x) :
    (x : ℂ) ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff'.mpr (hx.algebraMap (B := ℂ)).tower_top

/-- A real algebraic integer that is a rational number is an integer. -/
theorem exists_intCast_eq_of_eq_ratCast {x : ℝ} (hx : IsIntegral ℤ x) {q : ℚ} (hq : x = q) :
    ∃ n : ℤ, x = n := by
  have h1 : IsIntegral ℤ (algebraMap ℚ ℝ q) := by
    rw [eq_ratCast, ← hq]
    exact hx
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    ((isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective).mp h1)
  exact ⟨n, by rw [hq, ← hn]; simp⟩

variable {ι : Type*} [Fintype ι]

/-- Let `d i` be real numbers, each at least as large as the absolute value of every complex
root of its minimal polynomial over `ℤ`, whose squares add up to an integer.  Then every
embedding of the field of algebraic numbers into `ℂ` fixes the squares `d i ^ 2`. -/
theorem algHom_sq_eq_of_sum_sq (d : ι → ℝ) (e : ι → algebraicClosure ℚ ℂ)
    (he : ∀ i, (e i : ℂ) = d i)
    (hdom : ∀ i (z : ℂ), aeval z (minpoly ℤ (d i)) = 0 → ‖z‖ ≤ d i)
    (N : ℤ) (hN : ∑ i, d i ^ 2 = N) (φ : algebraicClosure ℚ ℂ →ₐ[ℚ] ℂ) (i : ι) :
    φ (e i) ^ 2 = (d i : ℂ) ^ 2 := by
  have hroot : ∀ j, aeval (φ (e j)) (minpoly ℤ (d j)) = 0 := fun j => by
    refine aeval_algHom_eq_zero φ (e j) _ ?_
    rw [he j]
    have := aeval_algebraMap_apply ℂ (d j) (minpoly ℤ (d j))
    rw [minpoly.aeval, map_zero] at this
    exact this
  have hnorm : ∀ j, ‖φ (e j)‖ ≤ d j := fun j => hdom j _ (hroot j)
  have hsum : ∑ j, φ (e j) ^ 2 = N := by
    have h1 : ∑ j, e j ^ 2 = (N : algebraicClosure ℚ ℂ) := by
      apply (algebraMap (algebraicClosure ℚ ℂ) ℂ).injective
      rw [map_sum, map_intCast]
      have h2 : ((N : ℝ) : ℂ) = N := by push_cast; rfl
      rw [← h2, ← hN]
      push_cast
      exact Finset.sum_congr rfl fun j _ => congrArg (· ^ 2) (he j)
    rw [← map_intCast φ N, ← h1, map_sum]
    exact Finset.sum_congr rfl fun j _ => (map_pow φ _ 2).symm
  have hle : ∀ j, ‖φ (e j) ^ 2‖ ≤ d j ^ 2 := fun j => by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnorm j) 2
  have hre : ∀ j, (φ (e j) ^ 2).re ≤ d j ^ 2 := fun j => (Complex.re_le_norm _).trans (hle j)
  have hsumre : ∑ j, (φ (e j) ^ 2).re = ∑ j, d j ^ 2 := by
    rw [← Complex.re_sum, hsum, hN]
    simp
  have heq : (φ (e i) ^ 2).re = d i ^ 2 :=
    (Finset.sum_eq_sum_iff_of_le fun j _ => hre j).mp hsumre i (Finset.mem_univ i)
  have hn : (φ (e i) ^ 2).re = ‖φ (e i) ^ 2‖ :=
    le_antisymm (Complex.re_le_norm _) (heq ▸ hle i)
  have him : (φ (e i) ^ 2).im = 0 :=
    Complex.abs_re_eq_norm.mp (by rw [hn, abs_of_nonneg (norm_nonneg _)])
  apply Complex.ext
  · rw [heq, ← Complex.ofReal_pow, Complex.ofReal_re]
  · rw [him, ← Complex.ofReal_pow, Complex.ofReal_im]

/-- **Squares of dominant algebraic integers with an integer sum are integers.**  Let `d i` be
real algebraic integers, each at least as large as the absolute value of every complex root
of its minimal polynomial over `ℤ`.  If the squares `d i ^ 2` add up to an integer, then each
of them is an integer. -/
theorem exists_int_sq_of_sum_sq (d : ι → ℝ) (hint : ∀ i, IsIntegral ℤ (d i))
    (hdom : ∀ i (z : ℂ), aeval z (minpoly ℤ (d i)) = 0 → ‖z‖ ≤ d i)
    (N : ℤ) (hN : ∑ i, d i ^ 2 = N) (i : ι) : ∃ n : ℤ, d i ^ 2 = n := by
  let e : ι → algebraicClosure ℚ ℂ := fun j => ⟨(d j : ℂ), ofReal_mem_algebraicClosure (hint j)⟩
  obtain ⟨q, hq⟩ := exists_ratCast_eq_of_forall_algHom (e i ^ 2) fun φ => by
    rw [map_pow, algHom_sq_eq_of_sum_sq d e (fun _ => rfl) hdom N hN φ i]
    rfl
  refine exists_intCast_eq_of_eq_ratCast ((hint i).pow 2) (q := q) ?_
  have hq' : ((d i ^ 2 : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
    push_cast
    exact hq
  exact Complex.ofReal_injective hq'

/-- **An odd sum of squares forces integers.**  Let `d i` be real algebraic integers, each at
least as large as the absolute value of every complex root of its minimal polynomial over
`ℤ`, and let `c j i m` be integers such that `∑ i, c j i m * d i = d j * d m` and
`∑ j, c j i m * d j = d i * d m`.  If the squares `d i ^ 2` add up to an odd integer, then
every `d i` is an integer. -/
theorem exists_int_of_odd_sum_sq (d : ι → ℝ) (c : ι → ι → ι → ℤ)
    (hint : ∀ i, IsIntegral ℤ (d i))
    (hdom : ∀ i (z : ℂ), aeval z (minpoly ℤ (d i)) = 0 → ‖z‖ ≤ d i)
    (hleft : ∀ j m, ∑ i, (c j i m : ℝ) * d i = d j * d m)
    (hright : ∀ i m, ∑ j, (c j i m : ℝ) * d j = d i * d m)
    (N : ℤ) (hN : ∑ i, d i ^ 2 = N) (hodd : Odd N) (i : ι) : ∃ n : ℤ, d i = n := by
  classical
  let e : ι → algebraicClosure ℚ ℂ := fun j => ⟨(d j : ℂ), ofReal_mem_algebraicClosure (hint j)⟩
  have he : ∀ j, (e j : ℂ) = d j := fun _ => rfl
  have hfix : ∀ (φ : algebraicClosure ℚ ℂ →ₐ[ℚ] ℂ) (m : ι), φ (e m) = (d m : ℂ) := by
    intro φ
    have hsq : ∀ j, φ (e j) ^ 2 = (d j : ℂ) ^ 2 := algHom_sq_eq_of_sum_sq d e he hdom N hN φ
    have hleft' : ∀ j m, ∑ i, (c j i m : ℂ) * φ (e i) = φ (e j) * φ (e m) := by
      intro j m
      have h1 : ∑ i, (c j i m : algebraicClosure ℚ ℂ) * e i = e j * e m := by
        apply (algebraMap (algebraicClosure ℚ ℂ) ℂ).injective
        rw [map_sum, map_mul]
        have h2 := congrArg (Complex.ofReal) (hleft j m)
        push_cast at h2
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h2
        rw [map_mul, map_intCast]
        rfl
      rw [← map_mul, ← h1, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_intCast]
    have hright' : ∀ i m, ∑ j, (c j i m : ℂ) * (d j : ℂ) = (d i : ℂ) * d m := by
      intro i m
      have h2 := congrArg (Complex.ofReal) (hright i m)
      push_cast at h2
      exact h2
    set T : ℂ := ∑ i, φ (e i) * d i with hT
    have hkey : ∀ m, ((d m : ℂ) - φ (e m)) * T = 0 := by
      intro m
      have hA : ∑ j, ∑ i, (c j i m : ℂ) * φ (e i) * d j = (d m : ℂ) * T := by
        rw [Finset.sum_comm, hT, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc ∑ j, (c j i m : ℂ) * φ (e i) * d j
            = φ (e i) * ∑ j, (c j i m : ℂ) * d j := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = (d m : ℂ) * (φ (e i) * d i) := by rw [hright']; ring
      have hB : ∑ j, ∑ i, (c j i m : ℂ) * φ (e i) * d j = φ (e m) * T := by
        rw [hT, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        calc ∑ i, (c j i m : ℂ) * φ (e i) * d j
            = (∑ i, (c j i m : ℂ) * φ (e i)) * d j := by rw [Finset.sum_mul]
          _ = φ (e m) * (φ (e j) * d j) := by rw [hleft']; ring
      rw [sub_mul, ← hA, ← hB, sub_self]
    by_cases hT0 : T = 0
    · exfalso
      have hn : ∀ j, ∃ n : ℤ, d j ^ 2 = n := exists_int_sq_of_sum_sq d hint hdom N hN
      choose n hn using hn
      have hterm : ∀ j, (d j : ℂ) ^ 2 - φ (e j) * d j
          = ((2 * if φ (e j) = d j then 0 else n j : ℤ) : ℂ) := by
        intro j
        by_cases hj : φ (e j) = d j
        · rw [if_pos hj, hj]
          push_cast
          ring
        · rw [if_neg hj]
          have hneg : φ (e j) = -(d j : ℂ) :=
            (sq_eq_sq_iff_eq_or_eq_neg.mp (hsq j)).resolve_left hj
          have h3 : (d j : ℂ) ^ 2 = (n j : ℂ) := by
            exact_mod_cast congrArg Complex.ofReal (hn j)
          rw [hneg]
          push_cast
          rw [← h3]
          ring
      have hNeq : (N : ℂ) = ((2 * ∑ j, if φ (e j) = d j then 0 else n j : ℤ) : ℂ) := by
        have h4 : (N : ℂ) = ∑ j, ((d j : ℂ) ^ 2 - φ (e j) * d j) := by
          rw [Finset.sum_sub_distrib, ← hT, hT0, sub_zero]
          have h5 := congrArg (Complex.ofReal) hN
          push_cast at h5
          exact h5.symm
        rw [h4, Finset.mul_sum]
        push_cast
        exact Finset.sum_congr rfl fun j _ => by rw [hterm j]; push_cast; ring
      have hNeq' : N = 2 * ∑ j, if φ (e j) = d j then 0 else n j := by exact_mod_cast hNeq
      exact (Int.not_even_iff_odd.mpr hodd) ⟨_, by rw [hNeq']; ring⟩
    · intro m
      exact (sub_eq_zero.mp ((mul_eq_zero.mp (hkey m)).resolve_right hT0)).symm
  obtain ⟨q, hq⟩ := exists_ratCast_eq_of_forall_algHom (e i) fun φ => hfix φ i
  refine exists_intCast_eq_of_eq_ratCast (hint i) (q := q) ?_
  have hq' : ((d i : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
    push_cast
    exact hq
  exact Complex.ofReal_injective hq'

/-- **Products along the structure constants are integers.**  Let `d i` be positive real
algebraic integers, each at least as large as the absolute value of every complex root of its
minimal polynomial over `ℤ`, whose squares add up to an integer, and let `c j i m ≥ 0` be
integers with `d j * d i = ∑ m, c j i m * d m`.  If `c j i m ≠ 0`, then `d j * d i * d m` is
an integer: an embedding of the field of algebraic numbers changes the signs of `d j`, `d i`
and `d m` compatibly. -/
theorem exists_int_mul_mul_of_sum_sq (d : ι → ℝ) (c : ι → ι → ι → ℤ)
    (hpos : ∀ i, 0 < d i) (hc : ∀ j i m, 0 ≤ c j i m)
    (hint : ∀ i, IsIntegral ℤ (d i))
    (hdom : ∀ i (z : ℂ), aeval z (minpoly ℤ (d i)) = 0 → ‖z‖ ≤ d i)
    (hmul : ∀ j i, d j * d i = ∑ m, (c j i m : ℝ) * d m)
    (N : ℤ) (hN : ∑ i, d i ^ 2 = N) (j i m : ι) (hm : c j i m ≠ 0) :
    ∃ n : ℤ, d j * d i * d m = n := by
  classical
  let e : ι → algebraicClosure ℚ ℂ := fun l => ⟨(d l : ℂ), ofReal_mem_algebraicClosure (hint l)⟩
  have he : ∀ l, (e l : ℂ) = d l := fun _ => rfl
  have hfix : ∀ φ : algebraicClosure ℚ ℂ →ₐ[ℚ] ℂ,
      φ (e j * e i * e m) = ((e j * e i * e m : algebraicClosure ℚ ℂ) : ℂ) := by
    intro φ
    have hsq : ∀ l, φ (e l) ^ 2 = (d l : ℂ) ^ 2 := algHom_sq_eq_of_sum_sq d e he hdom N hN φ
    have hr : ∀ l, ∃ r : ℝ, φ (e l) = r ∧ (r = d l ∨ r = -d l) := fun l => by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq l) with h | h
      · exact ⟨d l, h, Or.inl rfl⟩
      · exact ⟨-d l, by rw [h]; push_cast; rfl, Or.inr rfl⟩
    choose r hr hrd using hr
    have hmul' : r j * r i = ∑ l, (c j i l : ℝ) * r l := by
      have h1 : e j * e i = ∑ l, (c j i l : algebraicClosure ℚ ℂ) * e l := by
        apply (algebraMap (algebraicClosure ℚ ℂ) ℂ).injective
        rw [map_sum, map_mul]
        have h2 := congrArg (Complex.ofReal) (hmul j i)
        push_cast at h2
        refine Eq.trans h2 (Finset.sum_congr rfl fun l _ => ?_)
        rw [map_mul, map_intCast]
        rfl
      have h3 := congrArg φ h1
      rw [map_mul, map_sum, hr, hr] at h3
      apply Complex.ofReal_injective
      push_cast
      rw [h3]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, map_intCast, hr]
    have hle : ∀ l, r l ≤ d l := fun l => by
      rcases hrd l with h | h
      · exact h.le
      · rw [h]; linarith [hpos l]
    have hge : ∀ l, -d l ≤ r l := fun l => by
      rcases hrd l with h | h
      · rw [h]; linarith [hpos l]
      · exact h.ge
    have hprod : r j * r i * r m = d j * d i * d m := by
      have hji : r j * r i = d j * d i ∨ r j * r i = -(d j * d i) := by
        rcases hrd j with h | h <;> rcases hrd i with h' | h' <;> rw [h, h']
        · exact Or.inl rfl
        · exact Or.inr (by ring)
        · exact Or.inr (by ring)
        · exact Or.inl (by ring)
      have hcm : (0 : ℝ) < c j i m := by
        exact_mod_cast lt_of_le_of_ne (hc j i m) (Ne.symm hm)
      rcases hji with h | h
      · have hs : ∑ l, (c j i l : ℝ) * (d l - r l) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          rw [← hmul, ← hmul', h, sub_self]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
          mul_nonneg (by exact_mod_cast hc j i l) (sub_nonneg.mpr (hle l))).mp hs m
          (Finset.mem_univ m)
        have h1 : r m = d m := by
          rcases mul_eq_zero.mp h0 with h2 | h2
          · exact absurd h2 hcm.ne'
          · linarith
        rw [h, h1]
      · have hs : ∑ l, (c j i l : ℝ) * (d l + r l) = 0 := by
          simp only [mul_add, Finset.sum_add_distrib]
          rw [← hmul, ← hmul', h]
          ring
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ =>
          mul_nonneg (by exact_mod_cast hc j i l) (by linarith [hge l])).mp hs m
          (Finset.mem_univ m)
        have h1 : r m = -d m := by
          rcases mul_eq_zero.mp h0 with h2 | h2
          · exact absurd h2 hcm.ne'
          · linarith
        rw [h, h1]
        ring
    rw [map_mul, map_mul, hr, hr, hr]
    have h4 := congrArg (Complex.ofReal) hprod
    push_cast at h4
    rw [h4]
    rfl
  obtain ⟨q, hq⟩ := exists_ratCast_eq_of_forall_algHom (e j * e i * e m) hfix
  refine exists_intCast_eq_of_eq_ratCast (((hint j).mul (hint i)).mul (hint m)) (q := q) ?_
  have hq' : ((d j * d i * d m : ℝ) : ℂ) = ((q : ℝ) : ℂ) := by
    push_cast
    exact hq
  exact Complex.ofReal_injective hq'

end Conjugates

variable {ι A : Type*} [Ring A]

/-- **Dimensions in a ring of integer Frobenius–Perron dimension are square roots of
integers.**  If the Frobenius–Perron dimension of a ring with a finite `ℤ₊`-basis is an
integer, then the square of the Frobenius–Perron dimension of every basis element is an
integer. -/
theorem exists_int_FPdim_basis_sq [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b) (N : ℤ)
    (hN : FPdimRing b = N) (i : ι) : ∃ n : ℤ, FPdim b (b i) ^ 2 = n := by
  cases nonempty_fintype ι
  rw [FPdimRing_eq_sum] at hN
  exact exists_int_sq_of_sum_sq (fun j => FPdim b (b j)) (isIntegral_FPdim_basis b hb)
    (fun j _ hz => norm_le_FPdim_basis_of_aeval_minpoly b hb j hz) N hN i

/-- **The grading of a ring of integer Frobenius–Perron dimension.**  If the Frobenius–Perron
dimension of a transitive ring with a finite `ℤ₊`-basis is an integer and the basis element
`b m` occurs in the product `b j * b i`, then the product of the Frobenius–Perron dimensions
of `b j`, `b i` and `b m` is an integer. -/
theorem exists_int_FPdim_mul_mul [Finite ι] (b : Basis ι ℤ A) (hb : IsZPlusBasis b)
    (hT : IsTransitiveZPlusRing b) (N : ℤ) (hN : FPdimRing b = N) (j i m : ι)
    (hm : b.repr (b j * b i) m ≠ 0) :
    ∃ n : ℤ, FPdim b (b j) * FPdim b (b i) * FPdim b (b m) = n := by
  cases nonempty_fintype ι
  rw [FPdimRing_eq_sum] at hN
  refine exists_int_mul_mul_of_sum_sq (fun l => FPdim b (b l)) (fun j i m => b.repr (b j * b i) m)
    (FPdim_basis_pos b hb hT) hb (isIntegral_FPdim_basis b hb)
    (fun l _ hz => norm_le_FPdim_basis_of_aeval_minpoly b hb l hz) (fun j i => ?_) N hN j i m hm
  rw [← FPdim_mul b hb hT]
  conv_lhs => rw [← b.sum_repr (b j * b i)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_zsmul, zsmul_eq_mul]

/-- **A fusion ring of odd Frobenius–Perron dimension is integral.**  If the Frobenius–Perron
dimension of a fusion ring is an odd integer, then the Frobenius–Perron dimension of every
basis element is an integer. -/
theorem FusionRing.exists_int_FPdim_basis_of_odd {b : Basis ι ℤ A} (hb : IsFusionRing b)
    (N : ℤ) (hN : FPdimRing b = N) (hodd : Odd N) (i : ι) : ∃ n : ℤ, FPdim b (b i) = n := by
  classical
  have := hb.2.2
  cases nonempty_fintype ι
  rw [FPdimRing_eq_sum] at hN
  refine exists_int_of_odd_sum_sq (fun j => FPdim b (b j)) (fun j i m => b.repr (b j * b i) m)
    (isIntegral_FPdim_basis b (isZPlusBasis hb))
    (fun j _ hz => norm_le_FPdim_basis_of_aeval_minpoly b (isZPlusBasis hb) j hz)
    (fun j m => ?_) (fun i m => ?_) N hN hodd i
  · have h := congrFun (leftMulReal_mulVec_FPdim hb (b j)) m
    simpa [Matrix.mulVec, dotProduct, leftMulReal_apply] using h
  · have h := congrFun (rightMulReal_mulVec_FPdim hb (b i)) m
    simpa [Matrix.mulVec, dotProduct, rightMulReal_apply] using h

end ZPlusRingB

namespace TensorCat

namespace GrothendieckRing

open CategoryTheory CategoryTheory.Limits MonoidalCategory ZPlusRingB

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k

/-- **Simple objects of a fusion category of integer dimension** (Proposition 9.6.9 (i)).  If
the sum of the squares of the Frobenius–Perron dimensions of the simple objects of a fusion
category, one for each isomorphism class, is an integer, then the square of the
Frobenius–Perron dimension of every simple object is an integer. -/
theorem exists_int_perronEigenvalue_mk_sq (N : ℤ)
    (hN : ∑ᶠ a : SimpleClass C, perronEigenvalue (mk a.out : GrothendieckRing C) ^ 2 = N)
    (X : C) [Simple X] : ∃ n : ℤ, perronEigenvalue (mk X : GrothendieckRing C) ^ 2 = n := by
  obtain ⟨b, hb', hb, hZ, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  have := finite_of_isFusion k b hb
  have hR : FPdimRing b = N := by
    rw [← hN]
    exact (finsum_congr fun a => by rw [perronEigenvalue_mk_eq_FPdim k b hb, hb']).symm
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨n, hn⟩ := exists_int_FPdim_basis_sq b hZ N hR (SimpleClass.mk X)
  refine ⟨n, ?_⟩
  rw [← hn, hb', ← mk_eq_of_iso e, perronEigenvalue_mk_eq_FPdim k b hb]

/-- **Fusion categories of odd dimension** (Corollary 9.6.10).  If the sum of the squares of
the Frobenius–Perron dimensions of the simple objects of a fusion category over an
algebraically closed field, one for each isomorphism class, is an odd integer, then the
Frobenius–Perron dimension of every simple object is an integer. -/
theorem exists_int_perronEigenvalue_mk_of_odd [IsAlgClosed k] (N : ℤ)
    (hN : ∑ᶠ a : SimpleClass C, perronEigenvalue (mk a.out : GrothendieckRing C) ^ 2 = N)
    (hodd : Odd N) (X : C) [Simple X] :
    ∃ n : ℤ, perronEigenvalue (mk X : GrothendieckRing C) = n := by
  obtain ⟨b, hb', hb, -, -⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  have hR : FPdimRing b = N := by
    rw [← hN]
    exact (finsum_congr fun a => by rw [perronEigenvalue_mk_eq_FPdim k b hb, hb']).symm
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨n, hn⟩ := FusionRing.exists_int_FPdim_basis_of_odd
    (isFusionRing_of_range_eq k b hb) N hR hodd (SimpleClass.mk X)
  refine ⟨n, ?_⟩
  rw [← hn, hb', ← mk_eq_of_iso e, perronEigenvalue_mk_eq_FPdim k b hb]

/-- **The grading of a fusion category of integer dimension** (Proposition 9.6.9 (ii)).  Let
the sum of the squares of the Frobenius–Perron dimensions of the simple objects of a fusion
category over an algebraically closed field, one for each isomorphism class, be an integer.
If `X`, `Y`, `Z` are simple objects and there is a non-zero morphism from `Z` to `X ⊗ Y`, then
the product of the Frobenius–Perron dimensions of `X`, `Y` and `Z` is an integer. -/
theorem exists_int_perronEigenvalue_mk_mul_mul [IsAlgClosed k] (N : ℤ)
    (hN : ∑ᶠ a : SimpleClass C, perronEigenvalue (mk a.out : GrothendieckRing C) ^ 2 = N)
    (X Y Z : C) [Simple X] [Simple Y] [Simple Z] (f : Z ⟶ X ⊗ Y) (hf : f ≠ 0) :
    ∃ n : ℤ, perronEigenvalue (mk X : GrothendieckRing C) * perronEigenvalue (mk Y)
      * perronEigenvalue (mk Z) = n := by
  obtain ⟨b, hb', hb, hZ, hT⟩ := exists_basis_isTransitiveZPlusRing k (C := C)
  have := finite_of_isFusion k b hb
  have hR : FPdimRing b = N := by
    rw [← hN]
    exact (finsum_congr fun a => by rw [perronEigenvalue_mk_eq_FPdim k b hb, hb']).symm
  have hmk : ∀ (W : C) [Simple W], b (SimpleClass.mk W) = mk W := fun W _ => by
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso W
    rw [hb', mk_eq_of_iso e]
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := IsLocallyFinite.finite_hom
  have hrepr : b.repr (b (SimpleClass.mk X) * b (SimpleClass.mk Y)) (SimpleClass.mk Z) ≠ 0 := by
    rw [hmk X, hmk Y, ← mk_tensor,
      repr_mk_eq_finrank_hom k b (X := fun a : SimpleClass C => a.out) (fun a => inferInstance)
        hb' (X ⊗ Y) (SimpleClass.mk Z)]
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso Z
    have h0 : 0 < finrank k ((SimpleClass.mk Z).out ⟶ X ⊗ Y) := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      refine ⟨e.hom ≫ f, fun h => hf ?_⟩
      have := congrArg (fun g => e.inv ≫ g) h
      simpa using this
    exact_mod_cast h0.ne'
  obtain ⟨n, hn⟩ := exists_int_FPdim_mul_mul b hZ hT N hR _ _ _ hrepr
  refine ⟨n, ?_⟩
  rw [← hn, hmk X, hmk Y, hmk Z, perronEigenvalue_mk_eq_FPdim k b hb,
    perronEigenvalue_mk_eq_FPdim k b hb, perronEigenvalue_mk_eq_FPdim k b hb]

end GrothendieckRing

end TensorCat
