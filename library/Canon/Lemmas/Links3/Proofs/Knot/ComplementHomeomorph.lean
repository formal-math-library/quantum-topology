import Canon.Bridge.Proofs.Knot.SphereLink
import Canon.Lemmas.Links3.Proofs.Topology.AmbientIsotopy
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHomTransport
import Canon.Published3.Knot.ComplementHomeomorph

/-!
# The homeomorphism of link complements given by an isotopy

Some proofs use links `Canon.Link` of `ℝ³` of period one. An ambient isotopy that carries such a
link onto another one gives a homeomorphism of their complements, which are those of the official
links. It is the official homeomorphism.

## Main result

* `Published3.Links.ComplementHomeomorph.complementHomeomorph_eq`: the two homeomorphisms are equal.
-/

open Knot

namespace Published3.Links.ComplementHomeomorph

variable {n : ℕ} {M M' : Canon.Link}

/-- The change of parameter of a link keeps its complement. -/
theorem coe_complement_ofPeriodOne (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents) :
    ((Link.ofPeriodOne M e).complement : Set (EuclideanSpace ℝ (Fin 3))) = M.complement :=
  congrArg compl (Link.carrier_ofPeriodOne M e)

/-- An isotopy of links of period one carries the points of the official links along. -/
theorem image_carrier_ofPeriodOne {e : Fin M.numComponents ≃ Fin M'.numComponents}
    {ψ : Canon.AmbientIsotopy} {g : Fin M.numComponents → Canon.CircleReparam}
    (H : ∀ i t, ψ.toFun 1 (M.curve i t) = M'.curve (e i) ((g i).toFun t))
    (e₁ : Fin n ≃ Fin M.numComponents) (e₂ : Fin n ≃ Fin M'.numComponents) :
    (AmbientIsotopy.official ψ).stage 1 '' (Link.ofPeriodOne M e₁).carrier =
      (Link.ofPeriodOne M' e₂).carrier := by
  rw [Link.carrier_ofPeriodOne, Link.carrier_ofPeriodOne]
  exact Canon.Link.image_eq_of_isotopy e ψ g H

/-- **The homeomorphism of complements** given by an isotopy of links of period one is the official
one, for every numbering of the components. -/
theorem complementHomeomorph_eq (e : Fin M.numComponents ≃ Fin M'.numComponents)
    (ψ : Canon.AmbientIsotopy) (g : Fin M.numComponents → Canon.CircleReparam)
    (H : ∀ i t, ψ.toFun 1 (M.curve i t) = M'.curve (e i) ((g i).toFun t))
    (e₁ : Fin n ≃ Fin M.numComponents) (e₂ : Fin n ≃ Fin M'.numComponents) :
    Canon.Link.complementHomeomorph e ψ g H =
      (Homeomorph.setCongr (coe_complement_ofPeriodOne M e₁).symm).trans
        (((AmbientIsotopy.official ψ).complementHomeomorph
          (image_carrier_ofPeriodOne H e₁ e₂)).trans
            (Homeomorph.setCongr (coe_complement_ofPeriodOne M' e₂))) :=
  rfl

end Published3.Links.ComplementHomeomorph
