import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceRefl
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.Composite
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.LeftUnit

/-!
# The identity monoidal homomorphism

The identity is a unit for composition of monoidal homomorphisms, up to equivalence, and carries the
cells of half-braidings of endomorphisms of the unit to themselves.

* `Supplements.compIdTransformation`, `Supplements.idCompTransformation`: the unit laws.
* `Supplements.cellAtOver_id`: cells of half-braidings.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FurtherProofs.EmergentFermions
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace Supplements

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}

variable (MB) in
/-- The identity monoidal homomorphism. -/
abbrev idHomomorphism : MonoidalHomomorphism MB MB :=
  .ofData (SymBicatId.monoidalId _) (SymBicatId.monoidalId_hta1 _) (SymBicatId.monoidalId_hta2 _)

/-- A monoidal homomorphism followed by the identity is equivalent to it. -/
def compIdTransformation (H : MonoidalHomomorphism MB MB') :
    MonoidalTransformation (FurtherNotions.compHomomorphism H (idHomomorphism MB')) H :=
  .ofData H.toMonoidalHomomorphismData.rightUnit
    H.toMonoidalHomomorphismData.isMonoidalTransformation_rightUnit

/-- A monoidal homomorphism preceded by the identity is equivalent to it. -/
def idCompTransformation (H : MonoidalHomomorphism MB MB') :
    MonoidalTransformation (FurtherNotions.compHomomorphism (idHomomorphism MB) H) H :=
  .ofData H.toMonoidalHomomorphismData.leftUnit
    H.toMonoidalHomomorphismData.isMonoidalTransformation_leftUnit

/-- At most one 2-morphism lies under another one along the identity. -/
theorem overCell_id_unique {z w X Y : M} {e : z ⟶ X} {e' : w ⟶ Y} (he : Bicategory.IsEquivalence e)
    {u u' : z ⟶ w} {p p' : X ⟶ Y} {n : u ≫ e' ≅ e ≫ p} {n' : u' ≫ e' ≅ e ≫ p'} {t : u ⟶ u'}
    {s s' : p ⟶ p'} (h : (Pseudofunctor.id M).OverCell n n' t s)
    (h' : (Pseudofunctor.id M).OverCell n n' t s') : s = s' := by
  have e₁ : t ▷ e' ≫ n'.hom = n.hom ≫ e ◁ s := h
  have e₂ : t ▷ e' ≫ n'.hom = n.hom ≫ e ◁ s' := h'
  exact SymBicatGeneral.whiskerLeft_injective_of_isEquivalence he _ _
    ((cancel_epi n.hom).1 (e₁.symm.trans e₂))

/-- The identity carries every cell of a half-braiding to itself. -/
theorem cellAtOver_id {f : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit} {x : M}
    (γ : CellAt (unitBraid MB).app (unitBraid MB).app f x) :
    CellAtOver (unitBraidSquares (SymBicatId.monoidalId MB.tensorUnit))
      (unitBraidSquares (SymBicatId.monoidalId MB.tensorUnit)) (idNat f) (𝟙 x) γ γ := by
  let I := SymBicatId.monoidalId MB.tensorUnit
  have hι : Bicategory.IsEquivalence I.ι.hom := .id _
  have he := isEquivalence_tensorEnd (H := I) (X := 𝟙 x) (Y := I.ι.hom) (.id x) hι
  have hc' := exists_cellAtOver (unitBraidSquares I) (unitBraidSquares I) (idNat f) hι (.id x)
  obtain ⟨c, hc⟩ := hc' γ
  obtain ⟨d, hd⟩ := hc' c
  have h := cellAtOver_composite hd hc
  have h' := cellAtOver_transform (θ := I.rightUnit) (c := I.rightUnit.unitMod)
    (c' := I.rightUnit.unitMod)
    (squaresAlong_unitBraidSquares (compIdTransformation (idHomomorphism MB)))
    (squaresAlong_unitBraidSquares (compIdTransformation (idHomomorphism MB)))
    (p := f) (nf := pasteNat (idNat f) (I.mapSquare (idNat f))) (nf₁ := idNat f)
    (I.unitsAlong_rightUnit (idNat f)) (.id x) (ρ_ (𝟙 x)) h
  have e : d = c := Iso.ext (Pseudofunctor.OverCell.unique_under he h' hc rfl)
  subst e
  have e' : γ = d := Iso.ext <| overCell_id_unique
    (isEquivalence_tensorEnd (H := I) (X := I.ι.hom) (Y := 𝟙 x) hι (.id x)) hc hd
  exact e' ▸ hd

end Supplements
