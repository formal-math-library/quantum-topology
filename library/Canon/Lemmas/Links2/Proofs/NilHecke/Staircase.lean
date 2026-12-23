import Canon.Lemmas.Links2.NilHecke.Centre
import Canon.Lemmas.NilHecke.StrandMorita
import Canon.Lemmas.NilHecke.StrandRep
import Canon.Published2.NilHecke.ArtinBasis

/-!
# Staircase monomials and subalgebras of the nilHecke algebra: the two versions

The proofs number the variables of the polynomials from `0` to `n`; the official definitions have
`n` variables.  So the notions of the proofs with the parameter `n` are the official ones for
`n + 1` variables, and the case without variables is left out.

## Main results

* `staircase_eq_staircase`, `staircaseSpan_eq_staircaseSpan`: the staircase exponents and the
  polynomials with these exponents agree.
* `staircaseBasis_reindex`: the bases of staircase monomials over the symmetric polynomials agree.
* `symmetricMultipliers_eq_map`: the symmetric polynomials in the dots agree.
-/

open MvPolynomial NilHecke

namespace Published2.Links.NilHecke

/-- The exponents `b` with `b_k ≤ n - k` for `k = 0, …, n` are the official staircase exponents in
`n + 1` variables. -/
theorem staircase_eq_staircase (n : ℕ) :
    MvPolynomial.staircase n = Published2.NilHecke.staircase (n + 1) := by
  simp only [MvPolynomial.staircase, Published2.NilHecke.staircase, Nat.add_sub_add_right]

/-- The polynomials all of whose exponents are staircase exponents are the official span of the
staircase monomials. -/
theorem staircaseSpan_eq_staircaseSpan (k : Type*) [Field k] (m : ℕ) :
    staircaseSpan m k = Published2.NilHecke.staircaseSpan k (m + 1) := by
  rw [staircaseSpan, restrictSupport_eq_span, staircase_eq_staircase]
  rfl

/-- The proofs number the basis of staircase monomials by the choices of numbers `b_k < n + 1 - k`,
and the official basis by the exponents themselves.  Up to this change of indices they agree. -/
theorem staircaseBasis_reindex (R : Type*) [CommRing R] [IsDomain R] (n : ℕ) :
    ∃ e : (Π k : Fin (n + 1), Fin (n + 1 - k)) ≃ Published2.NilHecke.staircase (n + 1),
      (∀ b k, (e b : Fin (n + 1) →₀ ℕ) k = b k) ∧
        (MvPolynomial.staircaseBasis R n).reindex e =
          Published2.NilHecke.staircaseBasis R (n + 1) := by
  have hmem (b) : staircaseExponent n b ∈ Published2.NilHecke.staircase (n + 1) :=
    staircase_eq_staircase n ▸ staircaseExponent_mem n b
  let e := Equiv.ofBijective (fun b => (⟨staircaseExponent n b, hmem b⟩ :
    Published2.NilHecke.staircase (n + 1)))
    ⟨fun b c h => staircaseExponent_injective n (congrArg Subtype.val h), fun ⟨c, hc⟩ => by
      obtain ⟨b, rfl⟩ := exists_staircaseExponent_eq n (staircase_eq_staircase n ▸ hc)
      exact ⟨b, rfl⟩⟩
  refine ⟨e, fun b k => rfl, Module.Basis.eq_of_apply_eq fun c => ?_⟩
  obtain ⟨b, rfl⟩ := e.surjective c
  rw [Module.Basis.reindex_apply, Equiv.symm_apply_apply, staircaseBasis_apply,
    Published2.NilHecke.staircaseBasis, Module.Basis.mk_apply]
  rfl

/-- The symmetric polynomials in the nilHecke algebra which the proofs present by the relations of
divided differences correspond to the official ones under the isomorphism `strandEquiv` of the two
presented algebras. -/
theorem symmetricMultipliers_eq_map (R : Type*) [CommRing R] (n : ℕ) :
    NilHeckeAlgebra.symmetricMultipliers R n =
      (Published2.NilHecke.symmetricPolynomials R (n + 1)).toSubmodule.map
        (strandEquiv R n).toLinearMap := by
  have h : (strandEquiv R n).toAlgHom.comp (Published2.NilHecke.ofPolynomial R (n + 1)) =
      NilHeckeAlgebra.polynomialInclusion R n :=
    algHom_ext fun i => by
      rw [AlgHom.comp_apply, Published2.NilHecke.ofPolynomial_X, AlgEquiv.coe_toAlgHom,
        strandEquiv_dot, NilHeckeAlgebra.polynomialInclusion_X_eq_x]
  ext x
  simp only [NilHeckeAlgebra.symmetricMultipliers, Published2.NilHecke.symmetricPolynomials, ← h]
  simp [AlgEquiv.eq_symm_apply]

end Published2.Links.NilHecke
