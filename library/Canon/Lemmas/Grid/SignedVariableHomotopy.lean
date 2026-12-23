/-
The variables of two columns of one component act alike on the minus grid homology, with signs.
-/
import Canon.Lemmas.Grid.SignedCountOp
import Canon.Lemmas.Grid.VariableHomotopy

/-!
# The action of the variables on the minus grid homology, with signs

Let `G` be a grid diagram, `k` a commutative ring and `S` signs that can serve over `k`: those of
a sign assignment, or any signs when `2 = 0` in `k`.  By Lemma 2.11 of Manolescu, Ozsváth, Szabó
and Thurston with the signs of their Section 4, multiplication by the variable of a column is
homotopic, on the associated graded object of the grid complex, to multiplication by the variable
of any other column of the same component of the link
(`Grid.Diagram.signedCountOp_homotopy_sum`).  This file carries the homotopy over to the free
module over the polynomial ring on the grid states and deduces that the two variables, and hence
the polynomials in the variables of two choices of one column on every component, act in the same
way on the minus grid homology.

## Main results

* `Grid.Diagram.exists_homotopy_X_smul_sub`: the difference of the variables of two columns of
  one component is null-homotopic.
* `Grid.Diagram.X_smul_eq_X_smul_of_isSignFunction`: the two variables act alike on the minus
  grid homology.
* `Grid.Diagram.rename_smul_eq_rename_smul`: two choices of one column on every component give
  the same action of the polynomial ring in the components on the minus grid homology.
-/

namespace Grid

namespace Diagram

open MvPolynomial

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] {S : EmptyRectB n → ℤˣ}

/-- **The homotopy between two variables of one component, with signs.**  For signs that can
serve over `k` and two columns `i` and `j` of the same component of the link, multiplication by
`U_i - U_j` on the free module over the polynomial ring on the grid states is null-homotopic for
the differential of the associated graded object of the grid complex. -/
theorem exists_homotopy_X_smul_sub (hS : IsSignFunction k S) {i j : Fin n}
    (h : G.comp i = G.comp j) :
    ∃ H : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[k]
        (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      ∀ c, G.gradedDifferential k S (H c) + H (G.gradedDifferential k S c) =
        (MvPolynomial.X i : MvPolynomial (Fin n) k) • c -
          (MvPolynomial.X j : MvPolynomial (Fin n) k) • c := by
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 h).exists_nat_pow_eq
  have hmul : ∀ a : Fin n, blockedMulVar k ∅ a = MonomialGenerators.mulVar k _ a := fun a => by
    unfold blockedMulVar
    exact if_neg (Finset.notMem_empty a)
  have key := G.signedCountOp_homotopy_sum (k := k) hS ∅ i t
  rw [ht, hmul, hmul, ← G.blockedBoundary_eq_signedCountOp (k := k) S ∅] at key
  let H₀ := ∑ s ∈ Finset.range t, G.signedCountOp k S ∅ (Pi.single ((G.next ^ (s + 1)) i) 1)
  refine ⟨(monomialEquiv n k).toLinearMap ∘ₗ H₀ ∘ₗ (monomialEquiv n k).symm.toLinearMap,
    fun c => ?_⟩
  obtain ⟨v, rfl⟩ := (monomialEquiv n k).surjective c
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [← G.monomialEquiv_blockedBoundary k S, ← G.monomialEquiv_blockedBoundary k S,
    LinearEquiv.symm_apply_apply, ← map_add, ← monomialEquiv_mulVar, ← monomialEquiv_mulVar,
    ← map_sub]
  exact congrArg _ (LinearMap.congr_fun key v)

/-- **The variables of one component act alike on the minus grid homology, with signs.**  For
signs that can serve over `k` and two columns `i` and `j` of the same component of the link, the
variables `U_i` and `U_j` act in the same way on the minus grid homology module. -/
theorem X_smul_eq_X_smul_of_isSignFunction (hS : IsSignFunction k S) {i j : Fin n}
    (h : G.comp i = G.comp j) (ξ : G.minusHomology k S) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • ξ =
      (MvPolynomial.X j : MvPolynomial (Fin n) k) • ξ := by
  obtain ⟨H, hH⟩ := G.exists_homotopy_X_smul_sub k hS h
  revert ξ
  unfold minusHomology minusDifferential
  rw [if_pos hS]
  intro ξ
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  rw [Submodule.mem_comap, LinearMap.mem_range]
  have hz' : G.gradedDifferential k S z = 0 := hz
  refine ⟨H z, ?_⟩
  have h3 := hH z
  rw [hz', map_zero, add_zero] at h3
  rw [h3]
  rfl

/-- **The action of the variables of the components on the minus grid homology does not depend
on the markings chosen.**  For signs that can serve over `k`, let `u` and `u'` choose columns of
the grid for the elements of an index set, the columns `u a` and `u' a` lying on the same
component of the link for every `a`.  Then a polynomial in variables indexed by this set acts on
the minus grid homology in the same way through the variables of the columns `u a` and through
those of the columns `u' a`. -/
theorem rename_smul_eq_rename_smul (hS : IsSignFunction k S) {σ : Type*} (u u' : σ → Fin n)
    (h : ∀ a, G.comp (u a) = G.comp (u' a)) (p : MvPolynomial σ k) (ξ : G.minusHomology k S) :
    MvPolynomial.rename u p • ξ = MvPolynomial.rename u' p • ξ := by
  induction p using MvPolynomial.induction_on generalizing ξ with
  | C a => rw [rename_C, rename_C]
  | add p q hp hq => rw [map_add, map_add, add_smul, add_smul, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, rename_X, rename_X, mul_smul, mul_smul, hp,
      G.X_smul_eq_X_smul_of_isSignFunction k hS (h a)]

end Diagram

end Grid
