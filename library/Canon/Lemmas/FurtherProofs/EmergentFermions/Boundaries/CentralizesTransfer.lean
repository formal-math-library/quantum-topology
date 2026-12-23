/-
Objects that centralize central homomorphisms, along monoidal equivalences.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.LiftHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.LawsTransfer
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.ReadingExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.ImageOfHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitHoms

/-!
# Centralizing along monoidal equivalences

Let `H` be a monoidal equivalence and `K` a central homomorphism into its target. The images under
`H` of the half-braided objects that centralize the lift of `K` centralize `K`. So if the unit of
the centre centralizes all central homomorphisms into the source, it does so in the target.

## Main results

* `FurtherProofs.EmergentFermions.IsBraidedImage.of_source_hom`: images of equivalent half-braided
  objects.
* `FurtherProofs.EmergentFermions.Centralizes.of_lift`
* `FurtherProofs.EmergentFermions.centralizes_unitBraided_of_areMonoidallyEquivalent`
-/

universe w w₀ w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {B' : Type u₂} [Bicategory.{w₂, v₂} B'] {MB' : MonoidalBicategory B'}
  {Z : Type u₀} [Bicategory.{w₀, v₀} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

section Lift

variable {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : B, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]

/-- A half-braided object that is an image of `X` is one of every object equivalent to `X`. -/
theorem IsBraidedImage.of_source_hom (hH : H.HTA1 MB MB')
    (E : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id B')) {X X' : HalfBraided MB}
    {Y : HalfBraided MB'} (f : X ⟶ X') (hf : Bicategory.IsEquivalence (TwoHalfBraiding.Hom.hom f))
    (h : IsBraidedImage H X Y) : IsBraidedImage H X' Y := by
  obtain ⟨e, sq, he, hn, hm⟩ := h
  have hy : Bicategory.IsEquivalence (e ≫ H.map f.hom) := he.comp (hf.map' H.toPseudofunctor)
  have hn' := squaresNatural_push E hy X'.braiding
  have hm' := squaresMonoidal_push E hy X'.braiding
  let g : Y ⟶ ⟨Y.obj, pushHalfBraiding E hy X'.braiding hH⟩ :=
    ⟨𝟙 _, pushCell E hy sq (pushSquare E hy X'.braiding) (λ_ _) f.cell,
      cellNatural_pushCell E hy _ f.cell hn hn' f.natural,
      cellMonoidal_pushCell E hy _ f.cell hn hn' f.natural hm hm' f.monoidal⟩
  exact IsBraidedImage.of_hom g (.id _) ⟨_, pushSquare E hy X'.braiding, hy, hn', hm'⟩

variable (hH : H.HTA1 MB MB') (hH' : H.HTA2 MB MB') {K : CentralHomomorphism Br MB'}
  (E : Pseudofunctor.Ends H.toPseudofunctor (Descent.hom K).toPseudofunctor)

/-- The data of a lifted central homomorphism lie under those of the homomorphism. -/
def liftTensorOver :
    TensorOver (Descent.hom (liftCentralHomomorphism hH hH' E)) (Descent.hom K) H E.trans where
  square := χSquareOver E
  over_χ := overCell_liftχNat E
  over_ω := overCell_liftω E

/-- The half-braidings of a lifted central homomorphism lie under those of the homomorphism. -/
def liftBraidingOver (a : Z) : BraidingOver (liftTensorOver hH hH' E) a where
  square := liftBraidSquares hH E a
  natural := squaresNatural_lift hH E a
  monoidal := squaresMonoidal_lift hH E a
  over_u b := overCell_liftU hH E a b

/-- Images of half-braided objects that centralize a lift centralize the homomorphism. -/
theorem Centralizes.of_lift {X : HalfBraided MB} {Y : HalfBraided MB'}
    (hX : Centralizes (liftCentralHomomorphism hH hH' E) X) (h : IsBraidedImage H X Y) :
    Centralizes K Y :=
  hX.image (liftBraidingOver hH hH' E) E.isEquivalence (cellsOver_liftCell hH E)
    (cellsOver_liftTensorCell hH E) h

end Lift

/-- **The unit centralizes, along monoidal equivalences.** If the unit of the centre of `B`
centralizes all central homomorphisms, so does that of an equivalent monoidal bicategory. -/
theorem centralizes_unitBraided_of_areMonoidallyEquivalent (k : Type w) [Field k]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    [∀ a b : B', Preadditive (a ⟶ b)] [∀ a b : B', Linear k (a ⟶ b)]
    (h : AreMonoidallyEquivalent k MB MB') (L : TensorLaws MB) (U₀ : CentreUnit MB)
    (h₀ : ∀ K : CentralHomomorphism Br MB, Centralizes K (unitBraided U₀)) (U : CentreUnit MB')
    (K : CentralHomomorphism Br MB') : Centralizes K (unitBraided U) := by
  obtain ⟨H', -, he⟩ := h
  let H := H'.toMonoidalHomomorphismData
  have hH : H.HTA1 MB MB' := H'.hta1
  have hH' : H.HTA2 MB MB' := H'.hta2
  have hb : H.toPseudofunctor.IsBiequivalence := he.isBiequivalence
  have := hb.2
  obtain ⟨E⟩ := Pseudofunctor.nonempty_ends hb (Descent.hom K).toPseudofunctor
  obtain ⟨E₀⟩ := Pseudofunctor.nonempty_ends hb (Pseudofunctor.id B')
  obtain ⟨f, hf⟩ := exists_hom_unitBraided L (pullCentreUnit E₀ hH U hH') U₀
  have hι := isEquivalence_ι H
  exact (h₀ (liftCentralHomomorphism hH hH' E)).of_lift hH hH' E (.of_source_hom hH E₀ f hf
    ⟨_, unitSquares H U, hι, squaresNatural_pull hι U.braiding, squaresMonoidal_pull hι U.braiding⟩)

end FurtherProofs.EmergentFermions

end
