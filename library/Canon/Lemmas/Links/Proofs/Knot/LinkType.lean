import Canon.Knot.Invariant
import Canon.Knot.NumComponents
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Links.Proofs.Knot.LinkOperations
import Canon.Other.Proofs.KnotPolynomial.Skein

/-!
# Link types and their numbers of components

`Canon.LinkType` is the set of oriented links of `ℝ³`, with components of period one, up to ambient
isotopy, and `Canon.LinkType.numComponents` is the number of components of a link type. The change
of parameter that identifies `Knot.Link` with `Canon.Link` identifies the equivalence classes
`Knot.Link.Class`, for all numbers of components, with these link types. The number of components of
a link type is the number `Knot.Link.numComponents` of connected components of the image of any link
of this type.

## Main results

* `Published.Links.LinkType.equiv`: the two sets of link types are in bijection.
* `Published.Links.LinkType.numComponents_equiv`: the numbers of components agree.
-/

noncomputable section

open scoped Manifold

namespace Published.Links.LinkType

open Published.Links.Knot

/-- The type of a link with components of period `2π`, as the type of the link with components of
period one. -/
def toLinkType (T : Σ n : ℕ, _root_.Knot.Link.Class (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Canon.LinkType :=
  Quot.lift (fun L => Quotient.mk _ (linkEquiv ⟨T.1, L⟩))
    (fun _ _ h => Quotient.sound (_root_.Knot.Link.isIsotopic_toPeriodOne_iff_equivalent.2 h)) T.2

/-- The equivalence classes of links with components of period `2π`, for all numbers of components,
are in bijection with the types of links with components of period one. -/
def equiv :
    (Σ n : ℕ, _root_.Knot.Link.Class (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) ≃ Canon.LinkType :=
  Equiv.ofBijective toLinkType <| by
    constructor
    · rintro ⟨n, ⟨L⟩⟩ ⟨n', ⟨L'⟩⟩ h
      have h' : L.toPeriodOne.IsIsotopic L'.toPeriodOne := Quotient.exact h
      obtain rfl : n = n' := Fin.equiv_iff_eq.1 (h'.elim fun e _ => ⟨e⟩)
      exact congrArg (Sigma.mk n)
        (Quot.sound (_root_.Knot.Link.isIsotopic_toPeriodOne_iff_equivalent.1 h'))
    · rintro ⟨M⟩
      exact ⟨⟨_, .mk (linkEquiv.symm M).2⟩, congrArg (Quotient.mk _) (linkEquiv.apply_symm_apply M)⟩

variable {n : ℕ} (L : _root_.Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The bijection of link types takes the class of a link to the type of the same link with
components of period one. -/
theorem equiv_mk : equiv ⟨n, .mk L⟩ = Quotient.mk _ (linkEquiv ⟨n, L⟩) :=
  rfl

/-- **`Canon.LinkType.numComponents` agrees with `Knot.Link.numComponents`.** The number of
components of the type of a link is the number of connected components of the image of the link. -/
theorem numComponents_equiv :
    Canon.LinkType.numComponents (equiv ⟨n, .mk L⟩) = L.numComponents :=
  L.card_connectedComponents_carrier.symm

/-- The same agreement for links with components of period one. -/
theorem numComponents_mk (M : Canon.Link) :
    Canon.LinkType.numComponents (Quotient.mk _ M) = (linkEquiv.symm M).2.numComponents :=
  ((linkEquiv.symm M).2.card_connectedComponents_carrier).symm

end Published.Links.LinkType
