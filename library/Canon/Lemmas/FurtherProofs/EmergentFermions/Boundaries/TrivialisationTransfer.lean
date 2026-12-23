/-
Trivialisations of central homomorphisms along monoidal equivalences.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.LiftHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Trivialisation
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.TrivialisedImage

/-!
# Trivialisations along monoidal equivalences

Let `H` be a monoidal equivalence, `K` a central homomorphism into its target and `Y'` an image of a
half-braided object `Y`. The trivialisations of `K` at `Y'` correspond to those of the lift of `K`
at `Y`.

* `FurtherProofs.EmergentFermions.Trivialisation.exists_iso_eq_iff_of_lift`
* `FurtherProofs.EmergentFermions.Trivialisation.exists_over`
* `FurtherProofs.EmergentFermions.Trivialisation.exists_under`
-/

universe w₀ w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.Trivialisation

variable {Z : Type u₀} [Bicategory.{w₀, v₀} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {MB' : MonoidalBicategory B'}

/-- The laws of a trivialisation. -/
theorem exists_iso_eq_iff {K : CentralHomomorphism Br MB} {Y : HalfBraided MB}
    {t : ∀ b, (K.halfBraiding b).app Y.obj ≫ Y.braiding.app (K.obj b) ≅ 𝟙 _} :
    (∃ s : Trivialisation K Y, s.iso = t) ↔
      (∀ b, IsCentralTrivialisation (X := (toHalfBraided K).obj b) (Y := Y) (t b)) ∧
      (∀ {b b' : Z} (f : b ⟶ b'), SquareComm (doubleSquare ((toHalfBraided K).map f) Y) (idNat _)
        (t b).hom (t b').hom) ∧
      ∀ b b' : Z, ∃ T, IsTensorTrivialisation (W := (toHalfBraided K).obj b)
          (W' := (toHalfBraided K).obj b') (Y := Y) (t b) (t b') T ∧
        SquareComm (pasteNat (K.tensorLift b b' Y.obj) (Y.braiding.squares (K.χ.hom.app (b, b'))))
          (idNat _) T.hom (t (MZ.tensorObj b b')).hom := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s.central, s.naturality, s.tensor⟩
  · exact fun h => ⟨⟨t, h.1, h.2.1, h.2.2⟩, rfl⟩

variable {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] {K : CentralHomomorphism Br MB'}
  (hH : H.HTA1 MB MB') (hH' : H.HTA2 MB MB')
  (E : Pseudofunctor.Ends H.toPseudofunctor (Descent.hom K).toPseudofunctor)
  (E' : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id B')) {Y : HalfBraided MB}
  {Y' : HalfBraided MB'} {i : Y'.obj ⟶ H.obj Y.obj} (hi : Bicategory.IsEquivalence i)
  {sY : BraidSquares H i Y.braiding.app Y'.braiding.app}
  (nY : SquaresNatural sY Y.braiding.squares Y'.braiding.squares)
  (mY : SquaresMonoidal sY Y.braiding.monoidality Y'.braiding.monoidality)
include hH hH' E' hi nY mY

/-- **Trivialisations over one another.** 2-isomorphisms over a family of 2-isomorphisms are a
trivialisation iff the family is one. -/
theorem exists_iso_eq_iff_of_lift
    {t' : ∀ b, (K.halfBraiding b).app Y'.obj ≫ Y'.braiding.app (K.obj b) ≅ 𝟙 _}
    {t : ∀ b, ((liftCentralHomomorphism hH hH' E).halfBraiding b).app Y.obj ≫
      Y.braiding.app ((liftCentralHomomorphism hH hH' E).obj b) ≅ 𝟙 _}
    (h : ∀ b, IsTrivialisationOver (X := (toHalfBraided (liftCentralHomomorphism hH hH' E)).obj b)
      (X' := (toHalfBraided K).obj b) (liftBraidSquares hH E b) sY (t' b) (t b)) :
    (∃ s : Trivialisation K Y', s.iso = t') ↔
      ∃ s : Trivialisation (liftCentralHomomorphism hH hH' E) Y, s.iso = t := by
  have hE := E.isEquivalence
  refine exists_iso_eq_iff.trans (.trans (and_congr (forall_congr' fun b =>
    (h b).isCentralTrivialisation_iff E' (hE b) hi (squaresNatural_lift hH E b)
      (squaresMonoidal_lift hH E b) nY mY) (and_congr
        (forall_congr' fun b => forall_congr' fun b' => forall_congr' fun f =>
          (h b).squareComm_doubleSquare_iff (cellsOver_liftCell hH E f) (h b') (hE b) (hE b') hi nY)
        (forall_congr' fun b => forall_congr' fun b' => ?_))) exists_iso_eq_iff.symm)
  have hE' := isEquivalence_tensorEnd (isEquivalence_tensorEnd (hE b) (hE b')) hi
  have key {V' : tensorFamily (K.halfBraiding b).app (K.halfBraiding b').app Y'.obj ≫
        Y'.braiding.app (MB'.tensorObj (K.obj b) (K.obj b')) ≅ 𝟙 _}
      {V : tensorFamily (liftBraiding hH E b).app (liftBraiding hH E b').app Y.obj ≫
        Y.braiding.app (MB.tensorObj (E.obj b) (E.obj b')) ≅ 𝟙 _}
      (hV : H.toPseudofunctor.OverCell (H.toPseudofunctor.compOver
          (tensorBraidSquares (liftBraidSquares hH E b) (liftBraidSquares hH E b') i)
          (sY (H.tensorEnd (E.app b) (E.app b'))))
        (H.toPseudofunctor.idOver (H.tensorEnd (H.tensorEnd (E.app b) (E.app b')) i)) V'.hom
        V.hom) :=
    and_congr (isTensorTrivialisation_iff (h b) (h b') hV (hE b) (hE b') hi mY)
      (Pseudofunctor.OverCell.squareComm_iff hE' (isEquivalence_tensorEnd (hE _) hi)
        (Pseudofunctor.OverCell.pasteNat (cellsOver_liftTensorCell hH E b b' i hi)
          (nY _ _ (isEquivalence_tensorEnd (hE b) (hE b')) (χSquareOver E b b')))
        (Pseudofunctor.OverCell.idNat _) hV (h (MZ.tensorObj b b')))
  constructor
  · rintro ⟨V', hV'⟩
    exact ⟨_, (key (V := H.toPseudofunctor.reflect₂Iso hE' _ _ V')
      (H.toPseudofunctor.overCell_reflect₂ hE' _ _ _)).1 hV'⟩
  · rintro ⟨V, hV⟩
    exact ⟨_, (key (V' := Pseudofunctor.under₂Iso hE' _ _ V)
      (Pseudofunctor.overCell_under₂ hE' _ _ _)).2 hV⟩

/-- **Trivialisations of a lift** lie under some of the homomorphism. -/
theorem exists_over (s : Trivialisation (liftCentralHomomorphism hH hH' E) Y) :
    ∃ s' : Trivialisation K Y', ∀ b, IsTrivialisationOver
      (X := (toHalfBraided (liftCentralHomomorphism hH hH' E)).obj b)
      (X' := (toHalfBraided K).obj b) (liftBraidSquares hH E b) sY (s'.iso b) (s.iso b) := by
  choose t' h using fun b => exists_isTrivialisationOver
    (X := (toHalfBraided (liftCentralHomomorphism hH hH' E)).obj b)
    (X' := (toHalfBraided K).obj b) (E.isEquivalence b) hi (liftBraidSquares hH E b) sY (s.iso b)
  obtain ⟨s', rfl⟩ := (exists_iso_eq_iff_of_lift hH hH' E E' hi nY mY h).2 ⟨s, rfl⟩
  exact ⟨s', h⟩

/-- **Trivialisations** lie over some of every lift. -/
theorem exists_under (s' : Trivialisation K Y') :
    ∃ s : Trivialisation (liftCentralHomomorphism hH hH' E) Y, ∀ b, IsTrivialisationOver
      (X := (toHalfBraided (liftCentralHomomorphism hH hH' E)).obj b)
      (X' := (toHalfBraided K).obj b) (liftBraidSquares hH E b) sY (s'.iso b) (s.iso b) := by
  choose t h using fun b => exists_isTrivialisationOver_of_image
    (X := (toHalfBraided (liftCentralHomomorphism hH hH' E)).obj b)
    (X' := (toHalfBraided K).obj b) (E.isEquivalence b) hi (liftBraidSquares hH E b) sY (s'.iso b)
  obtain ⟨s, rfl⟩ := (exists_iso_eq_iff_of_lift hH hH' E E' hi nY mY h).1 ⟨s', rfl⟩
  exact ⟨s, h⟩

end FurtherProofs.EmergentFermions.Trivialisation
