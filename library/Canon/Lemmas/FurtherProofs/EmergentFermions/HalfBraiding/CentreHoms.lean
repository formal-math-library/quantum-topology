/-
1-morphisms of the centre over given ones along a monoidal homomorphism.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.LiftHomomorphism
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.PushHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.PairImages

/-!
# 1-morphisms of the centre along a monoidal homomorphism

Let `H` be a monoidal homomorphism that is an equivalence on every category of 1-morphisms. Then
every 1-morphism between images of half-braided objects lies below one between the objects, and
1-morphisms below isomorphic ones are isomorphic. If the 2-morphisms between the images of a central
homomorphism are those of its source, then the same holds for its lift.

## Main results

* `FurtherProofs.EmergentFermions.exists_hom_under`
* `FurtherProofs.EmergentFermions.nonempty_iso_of_cellsOver`
* `FurtherProofs.EmergentFermions.bijective_map₂_liftCentral`
-/

universe w₀ w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {MB : MonoidalBicategory B} {MD : MonoidalBicategory D}
  {H : MonoidalHomomorphismData MB.tensorUnit MD.tensorUnit}
  [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]

section Homs

variable {X X' : HalfBraided MB} {Z Z' : HalfBraided MD} {e : Z.obj ⟶ H.obj X.obj}
  {e' : Z'.obj ⟶ H.obj X'.obj} {sq : BraidSquares H e X.braiding.app Z.braiding.app}
  {sq' : BraidSquares H e' X'.braiding.app Z'.braiding.app} (he : Bicategory.IsEquivalence e)
include he

/-- **1-morphisms between images lie below some between the half-braided objects.** -/
theorem exists_hom_under (hn : SquaresNatural sq X.braiding.squares Z.braiding.squares)
    (hm : SquaresMonoidal sq X.braiding.monoidality Z.braiding.monoidality)
    (hn' : SquaresNatural sq' X'.braiding.squares Z'.braiding.squares)
    (hm' : SquaresMonoidal sq' X'.braiding.monoidality Z'.braiding.monoidality) (g : Z ⟶ Z') :
    ∃ (f : X ⟶ X') (n : TwoHalfBraiding.Hom.hom g ≫ e' ≅ e ≫ H.map (TwoHalfBraiding.Hom.hom f)),
      CellsOver sq sq' n (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell g) ∧
      (Bicategory.IsEquivalence e' → Bicategory.IsEquivalence g → Bicategory.IsEquivalence f) := by
  obtain ⟨p, ⟨n⟩⟩ := H.toPseudofunctor.exists_over he (TwoHalfBraiding.Hom.hom g) e'
  exact ⟨⟨p, pullCell he sq sq' n (TwoHalfBraiding.Hom.cell g),
    cellNatural_pullCell he n _ hn hn' (TwoHalfBraiding.Hom.natural g),
    cellMonoidal_pullCell he n _ hn hn' (TwoHalfBraiding.Hom.natural g) hm hm'
      (TwoHalfBraiding.Hom.monoidal g)⟩, n,
    cellsOver_pullCell he n _ hn hn' (TwoHalfBraiding.Hom.natural g), fun he' hg =>
      isEquivalence_of_below _ (H.toPseudofunctor.isEquivalence_of_over he he'
        (.map' (HalfBraided.forget MD) hg) n)⟩

/-- **1-morphisms above isomorphic ones are isomorphic.** -/
theorem nonempty_iso_of_cellsOver {f f₁ : X ⟶ X'} {g g₁ : Z ⟶ Z'}
    {n : TwoHalfBraiding.Hom.hom g ≫ e' ≅ e ≫ H.map (TwoHalfBraiding.Hom.hom f)}
    {n₁ : TwoHalfBraiding.Hom.hom g₁ ≫ e' ≅ e ≫ H.map (TwoHalfBraiding.Hom.hom f₁)}
    (h : CellsOver sq sq' n (TwoHalfBraiding.Hom.cell f) (TwoHalfBraiding.Hom.cell g))
    (h₁ : CellsOver sq sq' n₁ (TwoHalfBraiding.Hom.cell f₁) (TwoHalfBraiding.Hom.cell g₁))
    (i : g ≅ g₁) : Nonempty (f ≅ f₁) :=
  ⟨HalfBraided.isoMk (X := X) (Y := X')
    (H.toPseudofunctor.reflect₂Iso he n n₁ ((HalfBraided.forget MD).map₂Iso i))
    (cellCompatible_of_over he h h₁ (H.toPseudofunctor.overCell_reflect₂ he _ _ _) i.hom.2)⟩

end Homs

/-- **The 2-morphisms between images of a lifted central homomorphism** are those of the source if
this holds for the central homomorphism. -/
theorem bijective_map₂_liftCentral {Z : Type u₀} [Bicategory.{w₀, v₀} Z] {MZ : MonoidalBicategory Z}
    {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
      MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD} (hH : H.HTA1 MB MD)
    (hH' : H.HTA2 MB MD) (J : Pseudofunctor.Ends H.toPseudofunctor
      K.toMonoidalHomomorphism.toMonoidalHomomorphismData.toPseudofunctor)
    (E : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id D)) {b b' : Z} {f g : b ⟶ b'}
    (h : Function.Bijective ((toHalfBraided K).map₂ : (f ⟶ g) → _)) : Function.Bijective
      ((toHalfBraided (liftCentralHomomorphism hH hH' J)).map₂ : (f ⟶ g) → _) := by
  refine ⟨fun η θ e => h.1 (Subtype.ext ?_), fun ψ => ?_⟩
  · exact Pseudofunctor.OverCell.unique_under (J.isEquivalence b') (J.overCell_map₂ η)
      (J.overCell_map₂ θ) (congrArg Subtype.val e)
  · have ht := Pseudofunctor.overCell_under₂ (J.isEquivalence b') (J.square f) (J.square g) ψ.1
    obtain ⟨η, hη⟩ := h.2 ⟨_, cellCompatible_of_under E (J.isEquivalence b')
      (cellsOver_liftCell hH J f) (cellsOver_liftCell hH J g) ht ψ.2⟩
    exact ⟨η, Subtype.ext (Pseudofunctor.OverCell.unique (J.isEquivalence b) (J.overCell_map₂ η) ht
      (congrArg Subtype.val hη))⟩

end FurtherProofs.EmergentFermions
