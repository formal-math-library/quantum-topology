/-
The abelian characters of links of period one and the official ones.
-/
import Canon.Bridge.Proofs.Knot.Unoriented
import Canon.Bridge.Proofs.Knot.WirtingerLabels
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.AbelianCharacter
import Canon.Published2.LinkCharacter

/-!
# Abelian characters of links

The links of the proofs are parametrised with period one, the official ones with period `2π`; the
change of parameter `Knot.Link.toPeriodOne` is a bijection between the two.  The abelian character
`Canon.Link.abelianCharacter` of a link of period one is the official abelian character
`Published2.LinkCharacter.abelianCharacter` of the same link, for all eigenvalues of the meridians
and at every base point.

## Main statements

* `Published2.Links.AbelianCharacter.abelianCharacter_toPeriodOne`: both characters agree.
* `Published2.Links.AbelianCharacter.exists_toPeriodOne_eq`: this covers all links of period one.
-/

open scoped Manifold
open Matrix.SpecialLinearGroup

namespace Published2.Links.AbelianCharacter

/-- **The abelian characters agree.**  At every class of loops the abelian character of a link of
period one has the value of the official character of the link. -/
theorem abelianCharacter_toPeriodOne {n : ℕ} (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (t : Fin n → ℂˣ) (y : ↥L.toPeriodOne.complement)
    (a : FundamentalGroup ↥L.toPeriodOne.complement y) :
    L.toPeriodOne.abelianCharacter t y a =
      (LinkCharacter.abelianCharacter L t (L.complementPeriodOne y)).1 (FundamentalGroup.map
        (L.complementPeriodOne : C(↥L.toPeriodOne.complement, L.complement)) y a) := by
  have h : (LinkCharacter.abelianRepresentation L t (L.complementPeriodOne y)
      (FundamentalGroup.map
        (L.complementPeriodOne : C(↥L.toPeriodOne.complement, L.complement)) y a)).1 = _ :=
    diag2_coe' (Units.ne_zero _)
  refine Eq.symm ((congrArg Matrix.trace h).trans ?_)
  rw [Matrix.trace_fin_two_of]
  simp only [L.componentLinkingHom_eq_angleHom y a]
  rfl

/-- Every link of period one is a link of period `2π` with another parameter. -/
theorem exists_toPeriodOne_eq (M : Canon.Link) :
    ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) M.numComponents, L.toPeriodOne = M :=
  ⟨_, Knot.Link.toPeriodOne_ofPeriodOne M⟩

end Published2.Links.AbelianCharacter
