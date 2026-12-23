import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.HomotopySquares
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.StrictEnd

/-!
# Endomorphisms of the units along a transformation of strict functors

A monoidal transformation between two strict functors with equivalences as components has a
comparison of units, a square between equivalences. Isomorphisms from the two values of an
endomorphism of the unit to the same endomorphism that correspond along the transformation commute
with this square.

## Main definitions

* `HigherFusion.LinearGrayCat.unitSquare`: the comparison of units.

## Main results

* `HigherFusion.LinearGrayCat.exists_agree`: isomorphisms that correspond along the transformation.
-/

universe w w₁ v u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w₁, v} B] {a b c : B} {z : a ⟶ a} {p : a ⟶ b} {q : a ⟶ c}
  {t : b ⟶ c} {f : b ⟶ b} {g : c ⟶ c}

/-- Squares that correspond along a triangle, as 2-morphisms between the legs of pastings. -/
theorem legsComm_threeSquares {s : z ≫ p ≅ p ≫ f} {r : z ≫ q ≅ q ≫ g} {n : f ≫ t ≅ t ≫ g}
    {m : p ≫ t ≅ q} (h : SquareComm (pasteNat s n) r m.hom m.hom) :
    LegsComm (sqVPaste (m ≪≫ (λ_ q).symm) n) (sqVPaste (idNat z) (m ≪≫ (λ_ q).symm)) s.inv
      r.inv := by
  refine LegsComm.inv s r ?_
  unfold SquareComm at h
  simp only [LegsComm, sqVPaste, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((pasteNat s n).hom ≫ m.hom ▷ g) ⊗≫ 𝟙 _ := by
      simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ (z ◁ m.hom ≫ r.hom) ⊗≫ 𝟙 _ := by rw [h]
    _ = _ := by bicategory

end CategoryTheory.Bicategory

namespace HigherFusion.LinearGrayCat

open FurtherNotions.PathGray FurtherProofs.MultifusionClassification

variable {k : Type w} [Field k] {C D : LinearGrayCat.{w, u} k (Fin 1)} {Φ Ψ : C ⟶ D}
  (θ : MonoidalTransformation (strictHom Φ) (strictHom Ψ))
  (hθ : ∀ a, Bicategory.IsEquivalence (θ.app a))

/-- The comparison of units of a monoidal transformation between strict functors, as a square
between equivalences. -/
def unitSquare : unitPath D 0 ⟶
    transObj (F := Functor.fn Φ 0 0) (G := Functor.fn Ψ 0 0) θ.toStrongTrans hθ (C.unit 0) :=
  ⟨(strictHom Φ).ι.hom, (strictHom Ψ).ι.hom, θ.unitMod ≪≫ (λ_ _).symm⟩

/-- Isomorphisms from the values of an endomorphism of the unit to the same endomorphism that
correspond along a monoidal transformation commute with its comparison of units. -/
theorem exists_agree {z : C.EndUnit 0} {z' : D.EndUnit 0} (a : (Functor.endMap Φ 0).obj z ≅ z')
    (b : (Functor.endMap Ψ 0).obj z ≅ z')
    (h : (weakEndIso θ).hom.app z ≫ ((strictEndIso Ψ).app z ≪≫ b).hom =
      ((strictEndIso Φ).app z ≪≫ a).hom) :
    ∃ ζ : unitSquare θ hθ ≫ ((transFun (F := Functor.fn Φ 0 0) (G := Functor.fn Ψ 0 0)
        θ.toStrongTrans hθ).map _ _).obj z ⟶ constHom z' ≫ unitSquare θ hθ,
      cell ζ.1.1 = cell a.hom ∧ cell ζ.1.2 = cell b.hom :=
  have h' := (MonoidalTransformationData.unitsAlong_conjSquare_iff
    θ.toMonoidalTransformationData ((strictEndIso Φ).app z ≪≫ a) ((strictEndIso Ψ).app z ≪≫ b)).2 h
  ⟨Path.Hom.homMk _ _ (legsComm_threeSquares h'), cell_conjSquare_strictEndIso Φ a,
    cell_conjSquare_strictEndIso Ψ b⟩

end HigherFusion.LinearGrayCat
