/-
Embedded loops as links of one component in the proofs and the official link of a smooth knot.
-/
import Canon.Lemmas.Links2.Proofs.SmoothLoop.EmbeddedLoop
import Canon.Published2.SmoothKnot

/-!
# Embedded loops as links

The proofs of the Kirby calculus regard an embedded loop of period one in space as a link with one
component.  The loop is `t ↦ c (exp (2π i t))` for a smooth embedding `c` of the circle, and the
link is the official link of the smooth knot `c`, run through in time one instead of `2π`.

## Main results

* `Published2.Links.SmoothLoop.toLink_eq`: the two links.
* `Published2.Links.SmoothLoop.exists_toLink_eq`: every embedded loop is of this form.
-/

open Function Real
open scoped Manifold ContDiff

namespace Published2.Links.SmoothLoop

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- **The link of an embedded loop** `t ↦ c (exp (2π i t))` is the official link of the smooth knot
`c`, run through in time one instead of `2π`. -/
theorem toLink_eq (h : Kirby.IsEmbeddedLoop γ) {c : Circle → EuclideanSpace ℝ (Fin 3)}
    (hc : ContMDiff (𝓡 1) (𝓡 3) ∞ c) (hinj : Injective c)
    (hd : ∀ z, Injective (mfderiv (𝓡 1) (𝓡 3) c z)) (hγ : ∀ t, γ t = c (Circle.exp (2 * π * t))) :
    h.toLink = (SmoothKnot.toLink c hc hinj hd).toPeriodOne := by
  obtain rfl : γ = fun t => c (Circle.exp (2 * π * t)) := funext hγ
  rfl

/-- Every embedded loop gives the official link of a smooth knot. -/
theorem exists_toLink_eq (h : Kirby.IsEmbeddedLoop γ) :
    ∃ (c : Circle → EuclideanSpace ℝ (Fin 3)) (hc : ContMDiff (𝓡 1) (𝓡 3) ∞ c) (hinj : Injective c)
      (hd : ∀ z, Injective (mfderiv (𝓡 1) (𝓡 3) c z)),
      h.toLink = (SmoothKnot.toLink c hc hinj hd).toPeriodOne := by
  obtain ⟨c, hc, hinj, hd, hγ⟩ := isEmbeddedLoop_iff_circle.1 h
  exact ⟨c, hc, hinj, hd, toLink_eq h hc hinj hd hγ⟩

end Published2.Links.SmoothLoop
