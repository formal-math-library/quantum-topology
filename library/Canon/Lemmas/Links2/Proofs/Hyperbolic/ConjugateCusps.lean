import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Conjugate
import Canon.Published2.KleinianCusps

/-!
# Cusp compactifications of conjugate groups

A Möbius transformation gives a homeomorphism between the cusp compactifications of a Kleinian group
and of its conjugate.  That of the proofs, `Hyperbolic.CuspCompactification.conjHomeomorph`, and the
official one are the same.
-/

open Hyperbolic
open scoped MatrixGroups Pointwise

namespace Published2.Links.Hyperbolic

/-- **The homeomorphisms between the cusp compactifications of conjugate groups agree**: that of the
proofs is the official one, for all groups `Γ` of isometries of hyperbolic 3-space and all matrices
`g` of `SL(2, ℂ)`.  The conjugate group is written as the image of `Γ` under conjugation in the one
and as a translate of `Γ` in the other. -/
theorem conjHomeomorph_eq (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (g : SL(2, ℂ)) :
    CuspCompactification.conjHomeomorph (Γ' := MulAut.conj (moebius g) • Γ) rfl =
      KleinianCusps.conjHomeomorph g :=
  Homeomorph.ext (Quot.ind fun _ => rfl)

end Published2.Links.Hyperbolic
