/-
Lines over simple closed curves are lifts of these curves.
-/
import Canon.Lemmas.Links2.Proofs.Covering.Deck
import Canon.Lemmas.Links2.Proofs.Surface.SimpleClosedCurve
import Canon.Published2.LiftedCurve
import Canon.Surface.ConjugacyProblem.Proofs.Twist.Axes

/-!
# Lines over curves

The proofs about conjugacy of mapping classes use lines: a simple closed curve on a surface, given
with period one, a lift of it to a covering, and a deck transformation that moves the lift by one
period.  The official notion starts from a closed curve on the circle.

## Main results

* `Published2.Links.Covering.lineEquiv`: a line is a simple closed curve with an official lift.
* `Published2.Links.Covering.lineEquiv_spec`: the lift and the deck transformation are the same.
-/

open NormalSurfaces.Conjugacy
open scoped Manifold

noncomputable section

namespace Published2.Links.Covering

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {E : Type} [TopologicalSpace E] {p : E → F}

/-- A line over the covering `p` is the same as a simple closed curve, read on the circle, together
with an official lift of it.  This holds for every map `p`. -/
def lineEquiv :
    Line p ≃ Σ γ : Canon.SimpleClosedCurve (𝓡 2) F,
      LiftedCurve p ⟨Surface.onCircle γ, (Surface.contMDiff_onCircle γ).continuous⟩ where
  toFun L := ⟨L.curve, L.lift, ⟨L.elt, (deckTransformations_eq p).le L.elt.2⟩,
    fun t => (L.proj t).trans (Surface.onCircle_exp L.curve t).symm, L.add_one⟩
  invFun L := ⟨L.1, L.2.line, ⟨L.2.deck, (deckTransformations_eq p).ge L.2.deck.2⟩,
    fun t => (L.2.proj_line t).trans (Surface.onCircle_exp L.1 t), L.2.line_add_one⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The curve, the lift and the deck transformation of a line are those of the official lift. -/
theorem lineEquiv_spec (L : Line p) :
    (lineEquiv L).1 = L.curve ∧ (lineEquiv L).2.line = L.lift ∧
      ((lineEquiv L).2.deck : E ≃ₜ E) = L.elt :=
  ⟨rfl, rfl, rfl⟩

end Published2.Links.Covering
