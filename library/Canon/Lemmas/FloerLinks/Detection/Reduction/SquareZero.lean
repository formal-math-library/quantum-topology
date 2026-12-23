/-
Representations of polynomials in which the square of every variable acts by zero.
-/
import Canon.Lemmas.FloerLinks.Basepoint.FreeOfContractions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Variables of square zero acting on a vector space

Let `K[X_i]` act on a vector space so that every `X_i²` acts by zero.  If the product of all
variables sends vectors `w_k` to independent vectors, then the products of the monomials without
squares and the `w_k` are independent.  So the dimension is at least `2 ^ (number of variables)`
as soon as the product of all variables is not zero, and a module over the algebra of two points
of dimension four times such a family is free.

## Main results

* `FloerLinks.Detection.Reduction.linearIndependent_monomial_apply`: the independence.
* `FloerLinks.Detection.Reduction.two_pow_card_le_finrank`: the bound.
* `FloerLinks.Detection.Reduction.free_of_pair`: freeness over the algebra of two points.
-/

namespace FloerLinks.Detection.Reduction

open MvPolynomial KhovanovB

variable {ι K M : Type*} [Fintype ι] [DecidableEq ι] [Field K] [AddCommGroup M] [Module K M]
  (φ : MvPolynomial ι K →ₐ[K] Module.End K M)

omit [Fintype ι] in
/-- Monomials that share a variable multiply to an action by zero. -/
theorem map_prod_mul_prod_eq_zero (hsq : ∀ i, φ (X i * X i) = 0) {S T : Finset ι} {i : ι}
    (hS : i ∈ S) (hT : i ∈ T) :
    φ ((∏ j ∈ S, X j) * ∏ j ∈ T, X j) = 0 := by
  rw [← Finset.mul_prod_erase S _ hS, ← Finset.mul_prod_erase T _ hT, mul_mul_mul_comm, map_mul,
    hsq, zero_mul]

/-- **Monomials without squares are independent** on vectors whose images under the product of
all variables are independent. -/
theorem linearIndependent_monomial_apply (hsq : ∀ i, φ (X i * X i) = 0) {κ : Type*} [Fintype κ]
    (w : κ → M) (hw : LinearIndependent K fun k => φ (∏ i, X i) (w k)) :
    LinearIndependent K fun z : Finset ι × κ => φ (∏ i ∈ z.1, X i) (w z.2) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices ∀ T : Finset ι, ∀ k, c (T, k) = 0 from fun z => this z.1 z.2
  intro T
  induction T using Finset.strongInduction with
  | _ T ih =>
    have h := congrArg (φ (∏ i ∈ Tᶜ, X i)) hc
    rw [map_sum, map_zero, Fintype.sum_prod_type, Finset.sum_eq_single T] at h
    · refine Fintype.linearIndependent_iff.1 hw _ (Eq.trans ?_ h)
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, ← Module.End.mul_apply, ← map_mul, Finset.prod_compl_mul_prod]
    · intro S _ hST
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hsub : S ⊆ T
      · simp [ih S (hsub.ssubset_of_ne hST) k]
      · obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.1 hsub
        rw [map_smul, ← Module.End.mul_apply, ← map_mul,
          map_prod_mul_prod_eq_zero φ hsq (Finset.mem_compl.2 hiT) hiS, LinearMap.zero_apply,
          smul_zero]
    · exact fun h => absurd (Finset.mem_univ T) h

/-- **A lower bound on the dimension**: if the product of all variables is not zero, the dimension
is at least two to the number of variables. -/
theorem two_pow_card_le_finrank [FiniteDimensional K M] (hsq : ∀ i, φ (X i * X i) = 0)
    (htop : φ (∏ i, X i) ≠ 0) : 2 ^ Fintype.card ι ≤ Module.finrank K M := by
  obtain ⟨v, hv⟩ : ∃ v, φ (∏ i, X i) v ≠ 0 := by
    by_contra h
    push Not at h
    exact htop (LinearMap.ext h)
  have h := (linearIndependent_monomial_apply φ hsq (fun _ : Unit => v)
    (LinearIndependent.of_subsingleton () hv)).fintype_card_le_finrank
  simpa using h

section Pair

variable {A : Type*} [AddCommGroup A] [Module K A] [Module (BasepointAlgebra K (Fin 2)) A]
  [IsScalarTower K (BasepointAlgebra K (Fin 2)) A] [FiniteDimensional K A]

open FloerLinks.Basepoint in
/-- **Freeness over the algebra of two points**: a module of dimension four times a family that
the product of the two variables sends to independent vectors is free. -/
theorem free_of_pair {κ : Type*} [Fintype κ] (w : κ → A)
    (hw : LinearIndependent K fun k => (var K 0 * var K 1) • w k)
    (hcard : 4 * Fintype.card κ = Module.finrank K A) :
    Module.Free (BasepointAlgebra K (Fin 2)) A := by
  classical
  let ψ : MvPolynomial (Fin 2) K →ₐ[K] Module.End K A :=
    (Algebra.lsmul K K A : BasepointAlgebra K (Fin 2) →ₐ[K] Module.End K A).comp
      (Ideal.Quotient.mkₐ K _)
  have hψ : ∀ f a, ψ f a = (Ideal.Quotient.mk _ f : BasepointAlgebra K (Fin 2)) • a :=
    fun f a => rfl
  have hsq : ∀ i, ψ (X i * X i) = 0 := fun i => LinearMap.ext fun a => by
    rw [hψ, map_mul]
    show (var K i * var K i) • a = 0
    rw [var_mul_self]; exact zero_smul (BasepointAlgebra K (Fin 2)) a
  have hli := linearIndependent_monomial_apply ψ hsq w (by
    simpa [hψ, Fin.prod_univ_two, map_mul, var, mul_smul] using hw)
  have hspan : Submodule.span K (Set.range fun z : Finset (Fin 2) × κ =>
      ψ (∏ i ∈ z.1, X i) (w z.2)) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by simp [hcard])
  refine Module.Free.of_basis (Module.Basis.mk (v := w) ?_ ?_)
  · rw [Fintype.linearIndependent_iff]
    intro g hg k
    choose a b b' d habd using fun k => exists_eq_combination K (g k)
    have hsum : ∑ z : Finset (Fin 2) × κ,
        (if z.1 = ∅ then a z.2 else if z.1 = {0} then b z.2 else if z.1 = {1} then b' z.2
          else d z.2) • ψ (∏ i ∈ z.1, X i) (w z.2) = 0 := by
      rw [Fintype.sum_prod_type]
      rw [show (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} from by decide]
      rw [← hg]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [habd k]
      have e : ({0, 1} : Finset (Fin 2)) ≠ {0} ∧ ({0, 1} : Finset (Fin 2)) ≠ {1} := by decide
      simp [hψ, var, add_smul, mul_smul, algebraMap_smul, ← add_assoc, e]
    have h0 := Fintype.linearIndependent_iff.1 hli _ hsum
    have h1 : a k = 0 := by simpa using h0 (∅, k)
    have h2 : b k = 0 := by simpa using h0 ({0}, k)
    have h3 : b' k = 0 := by simpa using h0 ({1}, k)
    have h4 : d k = 0 := by simpa [Finset.ext_iff] using h0 ({0, 1}, k)
    simp [habd k, h1, h2, h3, h4]
  · intro x _
    have hx : x ∈ Submodule.span K (Set.range fun z : Finset (Fin 2) × κ =>
      ψ (∏ i ∈ z.1, X i) (w z.2)) := hspan ▸ Submodule.mem_top
    refine (Submodule.span_le (p := (Submodule.span (BasepointAlgebra K (Fin 2))
      (Set.range w)).restrictScalars K)).2 ?_ hx
    rintro _ ⟨z, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self z.2))

end Pair

end FloerLinks.Detection.Reduction
