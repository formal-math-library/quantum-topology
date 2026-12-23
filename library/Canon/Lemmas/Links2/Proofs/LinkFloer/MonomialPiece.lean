import Canon.Lemmas.FloerAnalysis.LINK.MonomialPieces
import Canon.Lemmas.FloerAnalysis.MINUS.FilteredLaws

/-!
# Monomials in the bigraded pieces of a free complex

The proofs on link Floer complexes say by two inequalities when a monomial `U^m x` has degree `e`
and level at most `s`.  These are the monomials in the official piece of degree `e` and in the
official level `s` of the Alexander filtration.

## Main results

* `Published2.Links.LinkFloerDiagram.inPiece_iff`: for monomials.
* `Published2.Links.LinkFloerDiagram.monomialPiece_eq`: for the subgroups that they span.
-/

open FloerAnalysis FloerAnalysis.Link HeegaardFloer

namespace Published2.Links.LinkFloerDiagram

variable {G : Type*} {n : ℕ} {ι : Type} [DecidableEq ι] {M : G → ℤ} {comp : Fin n → ι}
  {A : G → ι → ℚ} {e : ℤ} {s : ι → ℚ}

/-- The subgroup that the monomials of degree `e` and level at most `s` span is the intersection of
the official piece of degree `e` and the official level `s`. -/
theorem monomialPiece_eq :
    monomialPiece M comp A (e, s) = maslovPiece M e ⊓ (alexanderLevel comp A s).toAddSubgroup := by
  ext c
  rw [AddSubgroup.mem_inf, MinusLaws.mem_maslovPiece_iff, Submodule.mem_toAddSubgroup,
    MinusLaws.mem_alexanderLevel_iff]
  constructor
  · intro h
    exact ⟨fun x m hm => (h x m (MvPolynomial.mem_support_iff.1 hm)).1,
      fun x m hm => (h x m (MvPolynomial.mem_support_iff.1 hm)).2⟩
  · intro h x m hm
    exact ⟨h.1 x m (MvPolynomial.mem_support_iff.2 hm), h.2 x m (MvPolynomial.mem_support_iff.2 hm)⟩

/-- The monomial `U^m x` has degree `e` and level at most `s` in the proofs exactly when it lies in
the official piece of degree `e` and in the official level `s`. -/
theorem inPiece_iff {x : G} {m : Fin n →₀ ℕ} :
    InPiece M comp A (e, s) x m ↔
      Finsupp.single x (MvPolynomial.monomial m 1) ∈ maslovPiece M e ∧
        Finsupp.single x (MvPolynomial.monomial m 1) ∈ alexanderLevel comp A s := by
  rw [← Submodule.mem_toAddSubgroup, ← AddSubgroup.mem_inf, ← monomialPiece_eq]
  constructor
  · intro h y m' hm
    obtain ⟨rfl, rfl⟩ := MinusLaws.mem_support_single_monomial (MvPolynomial.mem_support_iff.2 hm)
    exact h
  · exact fun h => h x m (by simp)

end Published2.Links.LinkFloerDiagram
