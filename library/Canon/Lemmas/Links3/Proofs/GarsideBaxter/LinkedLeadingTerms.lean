/-
The leading terms of the monomials in a linked algebra.
-/
import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Linked.Leading
import Canon.Lemmas.Links3.Proofs.GarsideBaxter.LeadingPBW

/-!
# The basis of a linked algebra has leading terms

Which bases with leading terms are leading bases of the proofs is said in
`Published3.Links.LeadingPBW.exists_leadingPBW_iff`.

* `Published3.Links.LinkedLeadingTerms.hasLeadingTerms_leadingPBW`: the basis of a linked algebra
  over a lattice has leading terms, for the height of the exponents and then the lexicographic order
  of their components, the last one first.
-/

namespace Published3.Links.LinkedLeadingTerms

open GarsideBaxter.FiniteGeneration.Pointed

/-- **The basis of a linked algebra has leading terms**, for the height of the exponents and then
the lexicographic order of their components, the last one first. -/
theorem hasLeadingTerms_leadingPBW {k : Type*} {ι τ σ : Type} {O : ℕ → Type} [Field k]
    [CharZero k] [DecidableEq ι] [Fintype ι] [Fintype σ] [∀ n, AddCommMonoid (O n)]
    [∀ n, LinearOrder (O n)]
    {D : Datum k (Multiplicative (τ → ℤ)) ι} {S : Linking D} (P : Linking.LeadingBases S σ O)
    {N : ℕ} (hN : ∀ i, S.comp i < N) :
    HasLeadingTerms (fun p => P.totalOrd N p.1) (P.leadingPBW hN).basis :=
  LeadingPBW.hasLeadingTerms_basis (P.leadingPBW hN)

end Published3.Links.LinkedLeadingTerms
