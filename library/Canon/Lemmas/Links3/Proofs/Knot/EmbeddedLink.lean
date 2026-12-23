import Canon.Bridge.Proofs.Knot.Link
import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.Embedding
import Canon.Published3.Knot.ImageLink

/-!
# Images of links of period one

The link that an embedding of space carries a link of period one to is, after the change of
parameter, the image of the link.

## Main results

* `Published3.Links.EmbeddedLink.ofPeriodOne_embedded`
-/

open scoped Manifold ContDiff

namespace Published3.Links.EmbeddedLink

/-- The change of parameter carries the image of a link of period one under an embedding of space
to the image of the link of period `2π`. -/
theorem ofPeriodOne_embedded (L : Canon.Link)
    {Ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hΨ : ContDiff ℝ ∞ Ψ)
    (hinj : Function.Injective Ψ) (hd : ∀ x, Function.Injective (fderiv ℝ Ψ x)) {n : ℕ}
    (e : Fin n ≃ Fin L.numComponents) :
    Knot.Link.ofPeriodOne (L.embedded hΨ hinj hd) e =
      imageLink (Knot.Link.ofPeriodOne L e) Ψ hΨ.contMDiff hinj
        fun x => by rw [mfderiv_eq_fderiv]; exact hd x :=
  Knot.Link.ext fun _ _ => rfl

end Published3.Links.EmbeddedLink
