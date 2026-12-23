/-
The variables of two columns of one component act alike on the minus grid homology.
-/
import Canon.Lemmas.Grid.CountOpHomotopy
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.Grid.MonomialModel

/-!
# The action of the variables on the minus grid homology in characteristic two

Let `G` be a grid diagram and `k` a ring of characteristic two.  By Lemma 2.11 of Manolescu,
Ozsváth, Szabó and Thurston, multiplication by the variable of a column is homotopic, on the
associated graded object of the grid complex, to multiplication by the variable of any other
column of the same component of the link (`Grid.Diagram.countOp_homotopy_sum`).  This file
carries the homotopy over to the free module over the polynomial ring on the grid states
(`Grid.Diagram.exists_homotopy_X_smul`) and deduces that the two variables act in the same way on
the minus grid homology (`Grid.Diagram.X_smul_eq_X_smul_of_comp_eq`): for a knot, all the
variables act alike.
-/

namespace Grid

namespace Diagram

open MvPolynomial

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k]

/-- The identification of the free `k`-module on the pairs `(x, m)` with the free module over the
polynomial ring on the grid states carries the shift of the exponent of the variable `U_j` to the
multiplication by `U_j`. -/
theorem monomialEquiv_mulVar (j : Fin n) (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    monomialEquiv n k (MonomialGenerators.mulVar k (Equiv.Perm (Fin n)) j v) =
      (MvPolynomial.X j : MvPolynomial (Fin n) k) • monomialEquiv n k v := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, smul_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, smul_add]
  | single g a =>
    obtain ⟨x, m⟩ := g
    have hexp : Finsupp.equivFunOnFinite.symm (m + Pi.single j 1) =
        Finsupp.single j 1 + Finsupp.equivFunOnFinite.symm m := by
      ext i
      rw [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.add_apply,
        Finsupp.equivFunOnFinite_symm_apply_apply, Pi.add_apply, add_comm, Finsupp.single_apply,
        Pi.single_apply]
      simp only [eq_comm]
    rw [MonomialGenerators.mulVar, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      monomialEquiv_single, monomialEquiv_single, Finsupp.smul_single, smul_eq_mul,
      MvPolynomial.X, monomial_mul, one_mul, hexp]

variable [CharP k 2]

/-- **The homotopy between two variables of one component.**  In characteristic two, for two
columns `i` and `j` of the same component of the link, multiplication by `U_i + U_j` on the free
module over the polynomial ring on the grid states is null-homotopic for the differential of the
associated graded object of the grid complex. -/
theorem exists_homotopy_X_smul (S : EmptyRectB n → ℤˣ) {i j : Fin n} (h : G.comp i = G.comp j) :
    ∃ H : (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k) →ₗ[k]
        (Equiv.Perm (Fin n) →₀ MvPolynomial (Fin n) k),
      ∀ c, G.gradedDifferential k S (H c) + H (G.gradedDifferential k S c) =
        (MvPolynomial.X i : MvPolynomial (Fin n) k) • c +
          (MvPolynomial.X j : MvPolynomial (Fin n) k) • c := by
  obtain ⟨t, ht⟩ := (G.comp_eq_comp_iff.1 h).exists_nat_pow_eq
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  have hd : G.blockedBoundary k S ∅ = G.countOp k ∅ 0 := by
    rw [G.blockedBoundary_eq_of_two_eq_zero h2 S (fun _ => 1) ∅, blockedBoundary_one_eq_countOp]
  have hmul : ∀ a : Fin n, blockedMulVar k ∅ a = MonomialGenerators.mulVar k _ a := fun a => by
    unfold blockedMulVar
    exact if_neg (Finset.notMem_empty a)
  have key := G.countOp_homotopy_sum (k := k) ∅ i t
  rw [ht, hmul, hmul] at key
  let H₀ := ∑ s ∈ Finset.range t, G.countOp k ∅ (Pi.single ((G.next ^ (s + 1)) i) 1)
  refine ⟨(monomialEquiv n k).toLinearMap ∘ₗ H₀ ∘ₗ (monomialEquiv n k).symm.toLinearMap,
    fun c => ?_⟩
  obtain ⟨v, rfl⟩ := (monomialEquiv n k).surjective c
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [← G.monomialEquiv_blockedBoundary k S, ← G.monomialEquiv_blockedBoundary k S,
    LinearEquiv.symm_apply_apply, hd, ← map_add, ← monomialEquiv_mulVar, ← monomialEquiv_mulVar,
    ← map_add]
  exact congrArg _ (LinearMap.congr_fun key v)

/-- **The variables of one component act alike on the minus grid homology.**  In characteristic
two, for two columns `i` and `j` of the same component of the link, the variables `U_i` and `U_j`
act in the same way on the minus grid homology module. -/
theorem X_smul_eq_X_smul_of_comp_eq (S : EmptyRectB n → ℤˣ) {i j : Fin n}
    (h : G.comp i = G.comp j) (ξ : G.minusHomology k S) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) • ξ =
      (MvPolynomial.X j : MvPolynomial (Fin n) k) • ξ := by
  have h2 : (2 : k) = 0 := CharTwo.two_eq_zero
  obtain ⟨H, hH⟩ := G.exists_homotopy_X_smul k S h
  revert ξ
  unfold minusHomology minusDifferential
  rw [if_pos (isSignFunction_of_two_eq_zero h2 S)]
  intro ξ
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  rw [Submodule.mem_comap, LinearMap.mem_range]
  have hz' : G.gradedDifferential k S z = 0 := hz
  have h2' : (2 : MvPolynomial (Fin n) k) = 0 := by
    rw [← map_ofNat (C : k →+* MvPolynomial (Fin n) k) 2, h2, map_zero]
  refine ⟨H z, ?_⟩
  have h3 := hH z
  rw [hz', map_zero, add_zero] at h3
  rw [h3]
  change _ = (MvPolynomial.X i : MvPolynomial (Fin n) k) • z -
    (MvPolynomial.X j : MvPolynomial (Fin n) k) • z
  have h4 : (MvPolynomial.X j : MvPolynomial (Fin n) k) • z +
      (MvPolynomial.X j : MvPolynomial (Fin n) k) • z = 0 := by
    rw [← two_smul (MvPolynomial (Fin n) k), h2', zero_smul]
  rw [eq_sub_iff_add_eq, add_assoc, h4, add_zero]

/-- In characteristic two, the powers of the variables of two columns of the same component of
the link act in the same way on the minus grid homology module. -/
theorem X_pow_smul_eq_X_pow_smul_of_comp_eq (S : EmptyRectB n → ℤˣ) {i j : Fin n}
    (h : G.comp i = G.comp j) (m : ℕ) (ξ : G.minusHomology k S) :
    (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ m • ξ =
      (MvPolynomial.X j : MvPolynomial (Fin n) k) ^ m • ξ := by
  induction m generalizing ξ with
  | zero => rw [pow_zero, pow_zero]
  | succ m ih =>
    rw [pow_succ, pow_succ, mul_smul, mul_smul, ih, G.X_smul_eq_X_smul_of_comp_eq k S h]

end Diagram

end Grid
