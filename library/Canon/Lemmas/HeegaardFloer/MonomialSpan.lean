/-
Subspaces of a free module over the polynomial ring in one variable over the field with two
elements that are spanned by elements `U^i x`.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Spans of monomials in a free module over `F₂[U]`

Let `G` be a set of generators and `P` a condition on the pairs of a generator `x` and an
exponent `i`.  In the free module on `G` over the polynomial ring `F₂[U]`, the subspace over
`F₂` spanned by the elements `U^i · x` with `P x i` consists of the elements all of whose
monomials satisfy `P`.

## Main results

* `HeegaardFloer.MonomialSpan.mem_span_iff`: the description of the span by monomials.
* `HeegaardFloer.MonomialSpan.single_X_pow_mem_span_iff`: the element `U^i · x` lies in the span
  exactly when `P x i`.
-/

namespace HeegaardFloer

namespace MonomialSpan

variable {G : Type*}

/-- In the field with two elements a non-zero element is one. -/
theorem eq_one_of_ne_zero (a : ZMod 2) (h : a ≠ 0) : a = 1 := by
  revert h; revert a; decide

/-- A monomial in the one variable `U` is a power of `U`. -/
theorem monomial_eq_X_pow (m : Fin 1 →₀ ℕ) :
    (MvPolynomial.monomial m (1 : ZMod 2)) = MvPolynomial.X 0 ^ m 0 := by
  rw [MvPolynomial.X_pow_eq_monomial]
  have hm : m = Finsupp.single 0 (m 0) := by
    refine Finsupp.ext fun k => ?_
    rw [Subsingleton.elim k 0, Finsupp.single_eq_same]
  rw [← hm]

/-- An element of the free module is the sum of its monomials `U^i · x`. -/
theorem eq_sum_monomials (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    c = ∑ x ∈ c.support, ∑ m ∈ (c x).support,
      Finsupp.single x ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ m 0) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single c]
  unfold Finsupp.sum
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff (c x)]
  rw [← Finsupp.singleAddHom_apply, map_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finsupp.singleAddHom_apply, eq_one_of_ne_zero _ (MvPolynomial.mem_support_iff.mp hm),
    monomial_eq_X_pow]

/-- The monomials of `U^i · x`: the generator is `x` and the exponent is `i`. -/
theorem eq_of_mem_support_single {x x' : G} {i : ℕ} {m : Fin 1 →₀ ℕ}
    (h : m ∈ ((Finsupp.single x ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ i) :
      G →₀ MvPolynomial (Fin 1) (ZMod 2)) x').support) : x' = x ∧ m 0 = i := by
  classical
  by_cases hx : x = x'
  · subst hx
    rw [Finsupp.single_eq_same, MvPolynomial.X_pow_eq_monomial] at h
    have hm := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset h)
    rw [hm, Finsupp.single_eq_same]
    exact ⟨rfl, rfl⟩
  · rw [Finsupp.single_eq_of_ne (Ne.symm hx)] at h
    simp at h

/-- An element lies in the span over the field with two elements of the elements `U^i · x`
with `P x i` exactly when each of its monomials `U^i · x` has `P x i`. -/
theorem mem_span_iff (P : G → ℕ → Prop) (c : G →₀ MvPolynomial (Fin 1) (ZMod 2)) :
    c ∈ Submodule.span (ZMod 2)
        {c : G →₀ MvPolynomial (Fin 1) (ZMod 2) | ∃ (x : G) (i : ℕ), P x i ∧
          c = Finsupp.single x (MvPolynomial.X 0 ^ i)} ↔
      ∀ x, ∀ m ∈ (c x).support, P x (m 0) := by
  classical
  constructor
  · intro h
    refine Submodule.span_induction (p := fun c _ => ∀ x, ∀ m ∈ (c x).support, P x (m 0))
      ?_ ?_ ?_ ?_ h
    · rintro c ⟨x, i, hxi, rfl⟩ x' m hm
      obtain ⟨rfl, rfl⟩ := eq_of_mem_support_single hm
      exact hxi
    · intro x m hm
      simp at hm
    · intro c c' _ _ hc hc' x m hm
      rw [Finsupp.add_apply] at hm
      rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
      · exact hc x m h
      · exact hc' x m h
    · intro r c _ hc x m hm
      rw [Finsupp.smul_apply] at hm
      exact hc x m (MvPolynomial.support_smul hm)
  · intro h
    rw [eq_sum_monomials c]
    refine Submodule.sum_mem _ fun x _ => Submodule.sum_mem _ fun m hm => ?_
    exact Submodule.subset_span ⟨x, m 0, h x m hm, rfl⟩

/-- The element `U^i · x` lies in the span of the elements `U^j · y` with `P y j` exactly when
`P x i`. -/
theorem single_X_pow_mem_span_iff (P : G → ℕ → Prop) (x : G) (i : ℕ) :
    (Finsupp.single x (MvPolynomial.X 0 ^ i) : G →₀ MvPolynomial (Fin 1) (ZMod 2)) ∈
        Submodule.span (ZMod 2)
          {c : G →₀ MvPolynomial (Fin 1) (ZMod 2) | ∃ (x : G) (i : ℕ), P x i ∧
            c = Finsupp.single x (MvPolynomial.X 0 ^ i)} ↔ P x i := by
  classical
  rw [mem_span_iff]
  constructor
  · intro h
    have hm : (Finsupp.single (0 : Fin 1) i) ∈
        ((Finsupp.single x ((MvPolynomial.X 0 : MvPolynomial (Fin 1) (ZMod 2)) ^ i) :
          G →₀ MvPolynomial (Fin 1) (ZMod 2)) x).support := by
      rw [Finsupp.single_eq_same, MvPolynomial.X_pow_eq_monomial, MvPolynomial.support_monomial,
        if_neg one_ne_zero]
      exact Finset.mem_singleton_self _
    have := h x _ hm
    rwa [Finsupp.single_eq_same] at this
  · intro h x' m hm
    obtain ⟨rfl, rfl⟩ := eq_of_mem_support_single hm
    exact h

end MonomialSpan

end HeegaardFloer
