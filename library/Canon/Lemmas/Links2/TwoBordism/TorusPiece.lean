/-
A closed 3-torus and the empty manifold as pieces of vertical gluings.
-/
import Canon.Lemmas.Bordism.BoundingPrecomp
import Canon.Lemmas.Bordism.TwoClosed

/-!
# A closed 3-torus as a piece of vertical gluings

The 3-torus and the empty 3-manifold are bordisms between bordisms without points.  Gluing the empty
manifold to either of them changes nothing.  The rotations of the torus show that a diffeomorphism
of a gluing is not determined by its values on the other pieces.

## Main definitions

* `Published2.TwoBordism.emptyPiece`, `Published2.TwoBordism.torusPiece`: the two bordisms.
-/

open scoped Manifold ContDiff
open BordismB BordismB.TwoBordism

noncomputable section

namespace Published2.TwoBordism

/-- The bordism without points between empty manifolds. -/
abbrev base : BordismB (ClosedOrientedManifold.empty 1) (ClosedOrientedManifold.empty 1) :=
  emptyBordism _ _

/-- The empty 3-manifold, as a bordism between bordisms without points. -/
def emptyPiece : TwoBordism base base :=
  letI : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) Empty :=
    ChartedSpace.empty _ _
  haveI : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Empty := ⟨fun x => isEmptyElim x⟩
  TwoBordism.ofClosed base base Empty Manifold.Orientation.ofIsEmpty

/-- The empty 3-manifold has no points. -/
instance : IsEmpty emptyPiece.carrier := inferInstanceAs (IsEmpty Empty)

/-- The 3-torus, as a bordism between bordisms without points. -/
def torusPiece : TwoBordism base base :=
  TwoBordism.ofClosed base base SolidTorus.ThreeTorus SolidTorus.threeTorusOrientation

/-- The torus glued to the empty manifold before it is the torus. -/
theorem isVerticalGluing_empty_torus :
    IsVerticalGluing emptyPiece torusPiece torusPiece (fun w => isEmptyElim w) id :=
  isVerticalGluing_ofClosed_right _ _ _

/-- The torus glued to the empty manifold after it is the torus. -/
theorem isVerticalGluing_torus_empty :
    IsVerticalGluing torusPiece emptyPiece torusPiece id (fun w => isEmptyElim w) :=
  isVerticalGluing_ofClosed_left _ _ _

/-- Two empty manifolds glued together are the empty manifold. -/
theorem isVerticalGluing_empty_empty :
    IsVerticalGluing emptyPiece emptyPiece emptyPiece (fun w => isEmptyElim w) id :=
  letI : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (1 + 1))) Empty :=
    ChartedSpace.empty _ _
  haveI : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (1 + 1))) Empty := ⟨fun x => isEmptyElim x⟩
  isVerticalGluing_ofClosed_right _ _ _

/-- Some diffeomorphism of the 3-torus is not the identity. -/
theorem exists_torusPiece_ne_refl :
    ∃ f : torusPiece.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)), (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯
      torusPiece.carrier, f ≠ Diffeomorph.refl _ _ _ := by
  obtain ⟨p⟩ := SolidTorus.nonempty_threeTorus
  exact ⟨SolidTorus.threeTorusRotation (Circle.exp Real.pi), fun h =>
    SolidTorus.threeTorusRotation_ne Circle.exp_pi_ne_one p
      (congrArg (fun g : SolidTorus.ThreeTorus ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (1 + 1)),
        (𝓡∂ 1).prod (𝓡∂ (1 + 1))⟯ SolidTorus.ThreeTorus => g p) h)⟩

end Published2.TwoBordism
