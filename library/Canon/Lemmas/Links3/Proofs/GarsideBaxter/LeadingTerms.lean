/-
The leading terms of the monomials in the elementary matrices.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.HeightOne.RegularQuotient
import Canon.Lemmas.Links3.Proofs.GarsideBaxter.LeadingPBW

/-!
# Leading bases without a torus have leading terms

Which bases with leading terms are leading bases of the proofs is said in
`Published3.Links.LeadingPBW.exists_leadingPBW_iff_of_isEmpty`.

* `Published3.Links.GarsideBaxter.hasLeadingTerms_basis`: a leading basis over the trivial torus has
  leading terms for the order of its exponents.
* `Published3.Links.GarsideBaxter.hasLeadingTerms_glLeadingPBW`: so has the basis of the monomials
  in the elementary matrices of the enveloping algebra of `gl_m`.
-/

namespace Published3.Links.GarsideBaxter

universe u

open _root_.GarsideBaxter.FiniteGeneration

/-- A leading basis over the trivial torus has leading terms for the order of its exponents. -/
theorem hasLeadingTerms_basis {k A σ τ O : Type*} [Field k] [Ring A] [Algebra k A] [IsEmpty τ]
    [AddCommMonoid O] [LinearOrder O] (P : LeadingPBW k A σ τ O) :
    Published3.HasLeadingTerms P.ord (P.basis.reindex (Equiv.prodUnique (σ → ℕ) (τ → ℤ))) :=
  ((LeadingPBW.exists_leadingPBW_iff_of_isEmpty P.ord_injective P.ord_zero_le P.wellFounded _).1
    ⟨P, rfl, rfl⟩).1

/-- The monomials in the elementary matrices are a basis of the enveloping algebra of `gl_m` with
leading terms, for the total degree of the exponents and then their lexicographic order. -/
theorem hasLeadingTerms_glLeadingPBW {k σ : Type u} [Field k] {m : Type} [Fintype m]
    [DecidableEq m] [Fintype σ] [LinearOrder σ] (e : σ ≃ m × m) :
    Published3.HasLeadingTerms (fun a : σ → ℕ => toLex (∑ s, a s, toLex a))
      ((glLeadingPBW (k := k) e).basis.reindex (Equiv.prodUnique (σ → ℕ) (PEmpty → ℤ))) :=
  hasLeadingTerms_basis (glLeadingPBW (k := k) e)

end Published3.Links.GarsideBaxter
