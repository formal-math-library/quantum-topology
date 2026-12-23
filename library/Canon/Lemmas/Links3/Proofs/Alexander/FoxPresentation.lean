/-
The Fox–Crowell presentation of an Alexander module in the proofs on rational surgery.
-/
import Canon.Lemmas.Links.Proofs.Alexander.FoxCrowell
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.FoxCrowell

/-!
# The Fox–Crowell presentation in the proofs on rational surgery

The proofs on rational surgery have their own isomorphism from the Alexander module of a presented
group to the quotient of the free module on the generators by the Fox derivatives of the relators
and of one more word.  It is the inverse of the official isomorphism
`Published.Alexander.foxCrowellPresentation`.
-/

namespace Published3.Links.FoxPresentation

open LaurentPolynomial

/-- **The isomorphism of the proofs on rational surgery is inverse to the official one.**  The
presentation, a surjection `π` of the free group, is read as the isomorphism
`Published.Links.FoxCrowell.presentedEquiv`, and the finitely supported functions on the generators
are read as functions. -/
theorem presentationEquiv_eq {α ι G : Type*} [DecidableEq α] [Fintype α] [Group G]
    (r : ι → FreeGroup α) (π : FreeGroup α →* G) (hπ : Function.Surjective π)
    (hr : π.ker = Subgroup.normalClosure (Set.range r)) (φ : G →* Multiplicative ℤ)
    (hφ : Function.Surjective φ) (w : FreeGroup α) (hw : φ (π w) = Multiplicative.ofAdd 1) :
    FurtherProofs.RationalSurgery.Alexander.Module.presentationEquiv r π φ w hπ hr hφ hw =
      (Published.Alexander.foxCrowellPresentation r
        (Published.Links.FoxCrowell.presentedEquiv r π hπ hr) φ hφ w hw).symm.trans
          (Published.Links.FoxCrowell.quotientEquiv r π hπ hr φ w) :=
  Published.Links.FoxCrowell.presentationEquiv r π hπ hr φ w hφ hw

end Published3.Links.FoxPresentation
