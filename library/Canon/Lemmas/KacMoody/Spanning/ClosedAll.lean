/-
The closure properties of the normal forms at every word.
-/
import Canon.Lemmas.KacMoody.Spanning.ClosedDot
import Canon.Lemmas.KacMoody.Spanning.ClosedCrossF
import Canon.Lemmas.KacMoody.Spanning.ClosedUnit
import Canon.Lemmas.KacMoody.Spanning.ClosedLunit

/-!
# The closure properties of the normal forms at every word

`KacMoody.Spanning.closed_all`: given the bubble slide through one strand, the normal forms
have the closure properties `KacMoody.Spanning.Closed` at every word, by induction on the word
for the order `KacMoody.Spanning.Lt`.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {c : X → I → kˣ} {Q : I → I → MvPolynomial (Fin 2) k}

/-- The normal forms have the closure properties `KacMoody.Spanning.Closed` at every word. -/
theorem closed_all [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hQ0 : ∀ i, Q i i = 0)
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i)) (a : X)
    (hS : BubbleSlide k α R a) (w : List (Letter I)) : Closed k α R a w := by
  refine lt_wf.induction (C := fun w => Closed k α R a w) w fun w ih => ?_
  have hdot := closed_dot a w ih
  have hdotF := closed_dotF a w ih
  exact
    { dot := hdot
      dotF := hdotF
      cross := closed_cross hQ0 hQsymm a w ih fun _ _ _ _ _ _ _ _ hw hT hB =>
        NF.base_cross hw hT hB
      crossF := closed_crossF hQ0 a w ih fun _ _ _ _ _ _ _ _ hw hT hB =>
        NF.base_crossF hw hT hB
      unit := closed_unit a w ih (unitBase hQ0 (fun s t => hQsymm t s) a)
      lunit := closed_lunit a w ih
      bub := closed_bub hS w hdot hdotF }

end Spanning

end KacMoody
