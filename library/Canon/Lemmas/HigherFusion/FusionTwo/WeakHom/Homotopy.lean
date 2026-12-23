import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Agree
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.HomotopyData

/-!
# Monoidal transformations of strict functors as homotopies

A monoidal transformation between the monoidal 2-functors of two strict functors, with equivalences
as components, gives a homotopy between the strict functors.  Isomorphisms from the two values of an
endomorphism of the unit that correspond along the transformation agree along the homotopy.
-/

universe w u

open CategoryTheory Bicategory
open FurtherNotions.PathGray FurtherProofs.MultifusionClassification

noncomputable section

namespace HigherFusion.LinearGrayCat

variable {k : Type w} [Field k] {C D : LinearGrayCat.{w, u} k (Fin 1)} {Φ Ψ : C ⟶ D}

/-- A monoidal transformation of strict functors with equivalences as components, as a homotopy. -/
def toHomotopy (θ : MonoidalTransformation (strictHom Φ) (strictHom Ψ))
    (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a)) : Homotopy Φ Ψ where
  trans
    | 0, 0 => θ.toStrongTrans
  isEquivalence {i j} := match i, j with
    | 0, 0 => hθ
  unit
    | 0 => unitSquare θ hθ
  tensor {i j l} := match i, j, l with
    | 0, 0, 0 => tensorSquare θ hθ
  unit_vertical
    | 0 => unitSquare_vertical θ hθ
  tensor_vertical {i j l} := match i, j, l with
    | 0, 0, 0 => tensorSquare_vertical θ hθ
  tensor_left {i j l} := match i, j, l with
    | 0, 0, 0 => tensorSquare_left θ hθ
  tensor_right {i j l} := match i, j, l with
    | 0, 0, 0 => tensorSquare_right θ hθ
  assoc {i j l m} := match i, j, l, m with
    | 0, 0, 0, 0 => tensorSquare_assoc θ hθ
  unit_left {i j} := match i, j with
    | 0, 0 => unitSquare_left θ hθ
  unit_right {i j} := match i, j with
    | 0, 0 => unitSquare_right θ hθ

/-- A monoidal transformation of strict functors with equivalences as components gives a homotopy
along which the isomorphisms agree that correspond along the transformation. -/
theorem exists_homotopy (θ : MonoidalTransformation (strictHom Φ) (strictHom Ψ))
    (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a)) : ∃ η : Homotopy Φ Ψ,
      ∀ (z : C.EndUnit 0) (z' : D.EndUnit 0) (a : (Functor.endMap Φ 0).obj z ≅ z')
        (b : (Functor.endMap Ψ 0).obj z ≅ z'),
        (weakEndIso θ).hom.app z ≫ ((strictEndIso Ψ).app z ≪≫ b).hom =
          ((strictEndIso Φ).app z ≪≫ a).hom → η.Agree a b :=
  ⟨toHomotopy θ hθ, fun _ _ a b h => exists_agree θ hθ a b h⟩

end HigherFusion.LinearGrayCat
