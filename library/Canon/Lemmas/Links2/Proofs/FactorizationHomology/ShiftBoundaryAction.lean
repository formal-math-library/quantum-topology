/-
The boundary action at a puncture, made from the slides of marked discs.
-/
import Canon.Lemmas.Links2.Proofs.FactorizationHomology.BoundaryAction
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Shift.Monoidal

/-!
# The boundary action at a puncture

On a universal cocone of values at families of discs in a punctured surface the proofs make the
slides of marked discs into a boundary action at the interval around the puncture,
`Canon.MarkedInterval.shiftBoundaryAction`. The official module category of the punctured surface,
given by the relation `FactorizationHomology.IsIntervalModuleOf`, has the same action.

## Main result

* `Published2.Links.ShiftBoundaryAction.exists_equivalence`
-/

universe w

open CategoryTheory MonoidalCategory InfinityCat PrTensor FactorizationHomology
  FactorizationHomology.Bridge
open Canon (DiscCocone MarkedInterval PresentableLinearCategory)

namespace Published2.Links.ShiftBoundaryAction

variable {k : Type w} [Field k] {A : CategoryTheory.Pr.{w, w, w + 1} k}
  [MonoidalCategory A.carrier] [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}
  {M : CategoryTheory.Pr.{w, w, w + 1} k} [MonoidalRightAction A.carrier M.carrier]
  {𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k}

/-- **The boundary action made from slides is the official action at a puncture.** Let `M` be the
official module category of a punctured surface, with the action of the coefficients `A` by
attaching discs along an embedded plane beside the puncture. For every universal cocone of the
punctured surface there is a linear and cocontinuous equivalence of its category with `M` that
carries the boundary action of the proofs to the action on `M`, naturally in the acting object. -/
theorem exists_equivalence (hθ : TensorCat.IsTwist θ) {S S' : Surface.{w + 1} false}
    [BoundarylessManifold S.corners S] [ConnectedSpace S] [BoundarylessManifold S'.corners S']
    {M₀ : Type} [TopologicalSpace M₀] [T2Space M₀] (h : S ≃ₜ M₀)
    {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S} {c : Surface.plane.{w + 1} false ⟶ S'}
    (hc : Surface.IsPlaneBesidePuncture e j c) (hM : IsIntervalModuleOf 𝔽 c A θ M) :
    letI := balancedBraided hθ
    ∀ {D : PresentableLinearCategory.{w, w, w + 1} k} {τ : DiscCocone k A.carrier D.carrier _}
      (hτ : τ.IsUniversal),
      ∃ Φ : D ⟶ ofPr M, Φ.functor.IsEquivalence ∧
        Nonempty ((MarkedInterval.shiftBoundaryAction (d := chartDisc h e) hτ).act ⋙
            (Functor.whiskeringRight _ _ _).obj Φ.functor ≅
          MonoidalRightAction.curriedAction A.carrier M.carrier ⋙
            (Functor.whiskeringLeft _ _ _).obj Φ.functor) := by
  let := balancedBraided hθ
  intro D τ hτ
  exact (FactorizationHomology.isJoining_puncture hθ h hc hM).exists_equivalence hτ
    (MarkedInterval.shiftBoundaryAction hτ)

end Published2.Links.ShiftBoundaryAction
