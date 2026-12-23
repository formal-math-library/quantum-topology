/-
The contraction of the middle line of two resolved tangle diagrams, in two versions.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.StackComplexIso
import Canon.Published3.Khovanov.ContractionIso

/-!
# The contraction of the middle line

The map `KhovanovArc.pairMap` contracts the middle line between two summands of the complexes of
two tangle diagrams that can be stacked.  It is the official contraction
`Published3.Khovanov.contraction` of the two resolutions, with the shifts of the complexes, and the
isomorphism `KhovanovArc.pairMapIso` is the official one.
-/

open CategoryTheory TangleB KhovanovArc

namespace Published3.Links.Contraction

variable {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)} {o₂ : D₂.Orientation}
  {o₁ : D₁.Orientation}
  (h : ∀ j, o₂.out (Sum.inr (Sum.inl j)) = !o₁.out (Sum.inr (Sum.inr j)))

/-- **The contraction of two summands is the official contraction.** -/
theorem contraction_eq_pairMap (L₂ : Finset D₂.Crossing) (L₁ : Finset D₁.Crossing) :
    Khovanov.contraction (resolutionAt_stackSet L₂ L₁) (shift_stackSet h L₂ L₁).symm =
      pairMap h L₂ L₁ :=
  rfl

/-- **The isomorphism of two summands is the official isomorphism.** -/
theorem contractionIso_eq_pairMapIso (hbij : ∀ L₂ L₁, Function.Bijective (pairMap h L₂ L₁).1)
    (L₂ : Finset D₂.Crossing) (L₁ : Finset D₁.Crossing) :
    Khovanov.contractionIso (resolutionAt_stackSet L₂ L₁) (shift_stackSet h L₂ L₁).symm =
      pairMapIso h hbij L₂ L₁ :=
  rfl

end Published3.Links.Contraction
