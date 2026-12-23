/-
Drinfeld centres along monoidal equivalences.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.LiftHomomorphism
import Canon.Lemmas.HigherFusion.FusionTwo.CentreTransfer.PushHom
import Canon.Lemmas.HigherFusion.FusionTwo.LinearCentre
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm

/-!
# The Drinfeld centre passes along monoidal equivalences

If `H : C ⟶ C'` is a monoidal biequivalence and `K : Z ⟶ C'` exhibits `Z` as a Drinfeld centre of
`C'`, the lift of `K` along `H` exhibits it as one of `C` (`isDrinfeldCentre_lift`).  So being the
Drinfeld centre of a linear monoidal bicategory only depends on it up to monoidal equivalence
(`isLinearDrinfeldCentre_of_areMonoidallyEquivalent`).
-/

universe w w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace HigherFusion

open CategoryTheory.Bicategory.MonoidalHomomorphismData

variable {Z : Type u₃} [Bicategory.{w₃, v₃} Z] {M : Type u₁} [Bicategory.{w₁, v₁} M]
  {M' : Type u₂} [Bicategory.{w₂, v₂} M'] {MZ : MonoidalBicategory Z}
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}
  {H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit}
  [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence]
  (h₁ : H.HTA1 MB MB') (h₂ : H.HTA2 MB MB') {K : CentralHomomorphism Br MB'}
  (E : Pseudofunctor.Ends H.toPseudofunctor
    K.toMonoidalHomomorphism.toMonoidalHomomorphismData.toPseudofunctor)
  (E₀ : Pseudofunctor.Ends H.toPseudofunctor (Pseudofunctor.id M'))

include E₀ in
/-- The lift of a central homomorphism that exhibits a Drinfeld centre exhibits one. -/
theorem isDrinfeldCentre_lift (hK : K.IsDrinfeldCentre) :
    (liftCentralHomomorphism h₁ h₂ E).IsDrinfeldCentre := by
  refine ⟨fun a h => ?_, fun b b' => ?_⟩
  · have hid := isEquivalence_id (H.obj a)
    obtain ⟨b, f, eqv, hf⟩ := hK.exists_equivalence (H.obj a) (pushHalfBraiding E₀ hid h h₁)
    have hfe : Bicategory.IsEquivalence f.hom := hf ▸ ⟨eqv.inv, ⟨eqv.unit⟩, ⟨eqv.counit⟩⟩
    obtain ⟨p, ⟨n⟩⟩ := H.toPseudofunctor.exists_over (E.isEquivalence b) f.hom (𝟙 (H.obj a))
    obtain ⟨q, ⟨η⟩, ⟨ε⟩⟩ :=
      H.toPseudofunctor.isEquivalence_of_over (E.isEquivalence b) hid hfe n
    exact ⟨b,
      { hom := p
        cell := pullCell (E.isEquivalence b) (liftBraidSquares h₁ E b) (pushSquare E₀ hid h) n
          f.cell
        natural := cellNatural_pullCell (E.isEquivalence b) n f.cell (squaresNatural_lift h₁ E b)
          (squaresNatural_push E₀ hid h) f.natural
        monoidal := cellMonoidal_pullCell (E.isEquivalence b) n f.cell
          (squaresNatural_lift h₁ E b) (squaresNatural_push E₀ hid h) f.natural
          (squaresMonoidal_lift h₁ E b) (squaresMonoidal_push E₀ hid h) f.monoidal },
      Bicategory.Equivalence.mkOfAdjointifyCounit η ε, rfl⟩
  have := hK.isEquivalence_lift b b'
  refine { faithful := ⟨fun {f g η θ} h => ?_⟩, full := ⟨fun {f g} ψ => ?_⟩,
           essSurj := ⟨fun φ => ?_⟩ }
  · have e : K.map₂ η = K.map₂ θ :=
      Pseudofunctor.OverCell.unique_under (E.isEquivalence b') (E.overCell_map₂ η)
        (E.overCell_map₂ θ) (congrArg Subtype.val h)
    exact (K.lift b b').map_injective (Subtype.ext e)
  · have ht := Pseudofunctor.overCell_under₂ (E.isEquivalence b') (E.square f) (E.square g) ψ.1
    obtain ⟨η, hη⟩ := (K.lift b b').map_surjective (X := f) (Y := g)
      ⟨_, cellCompatible_of_under E₀ (E.isEquivalence b') (cellsOver_liftCell h₁ E f)
        (cellsOver_liftCell h₁ E g) ht ψ.2⟩
    exact ⟨η, Subtype.ext (Pseudofunctor.OverCell.unique (E.isEquivalence b) (E.overCell_map₂ η) ht
      (congrArg Subtype.val hη))⟩
  · obtain ⟨u, ⟨n⟩⟩ := H.toPseudofunctor.exists_under (E.isEquivalence b') (E.app b) φ.hom
    have hγ := cellsOver_pushCell E₀ (E.isEquivalence b') n φ.cell (squaresNatural_lift h₁ E b)
      (squaresNatural_lift h₁ E b') φ.natural
    let ψ : TwoHalfBraiding.Hom (K.halfBraiding b) (K.halfBraiding b') :=
      { hom := u
        cell := pushCell E₀ (E.isEquivalence b') (liftBraidSquares h₁ E b)
          (liftBraidSquares h₁ E b') n φ.cell
        natural := cellNatural_pushCell E₀ (E.isEquivalence b') n φ.cell
          (squaresNatural_lift h₁ E b) (squaresNatural_lift h₁ E b') φ.natural
        monoidal := cellMonoidal_pushCell E₀ (E.isEquivalence b') n φ.cell
          (squaresNatural_lift h₁ E b) (squaresNatural_lift h₁ E b') φ.natural
          (squaresMonoidal_lift h₁ E b) (squaresMonoidal_lift h₁ E b') φ.monoidal }
    let f := (K.lift b b').objPreimage ψ
    let i := (K.lift b b').objObjPreimageIso ψ
    let t : K.map f ≅ u := ⟨i.hom.1, i.inv.1, congrArg Subtype.val i.hom_inv_id,
      congrArg Subtype.val i.inv_hom_id⟩
    let s := H.toPseudofunctor.reflect₂Iso (E.isEquivalence b) (E.square f) n t
    exact ⟨f, ⟨⟨⟨s.hom, cellCompatible_of_over (E.isEquivalence b) (cellsOver_liftCell h₁ E f)
        hγ (H.toPseudofunctor.overCell_reflect₂ (E.isEquivalence b) _ _ _) i.hom.2⟩,
      ⟨s.inv, cellCompatible_of_over (E.isEquivalence b) hγ (cellsOver_liftCell h₁ E f)
        (H.toPseudofunctor.overCell_reflect₂ (E.isEquivalence b) _ _ _) i.inv.2⟩,
      Subtype.ext s.hom_inv_id, Subtype.ext s.inv_hom_id⟩⟩⟩

section Linear

variable (k : Type w) [Field k] [∀ a b : Z, Preadditive (a ⟶ b)]
  [∀ a b : Z, Linear k (a ⟶ b)] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)] [∀ a b : M', Preadditive (a ⟶ b)]
  [∀ a b : M', Linear k (a ⟶ b)]

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- A monoidal bicategory monoidally equivalent to a linear one is linear. -/
theorem isLinear_of_areMonoidallyEquivalent (h : AreMonoidallyEquivalent k MB MB')
    (hl : MB'.IsLinear k) : MB.IsLinear k :=
  let ⟨H, hH, he⟩ := h
  isLinear_of_injective H hl hH fun {a b} _ _ _ _ e =>
    have := he.isBiequivalence.2 a b
    (H.toPseudofunctor.mapFunctor a b).map_injective e

omit [∀ a b : M, (H.toPseudofunctor.mapFunctor a b).IsEquivalence] in
/-- A linear monoidal bicategory monoidally equivalent to one with Drinfeld centre `Z` has
Drinfeld centre `Z`. -/
theorem isLinearDrinfeldCentre_of_areMonoidallyEquivalent
    (h : AreMonoidallyEquivalent k MB MB') (hZ : IsLinearDrinfeldCentre Br k MB') :
    IsLinearDrinfeldCentre Br k MB := by
  have hB := isLinear_of_areMonoidallyEquivalent k h hZ.2.1
  obtain ⟨H, hl, he⟩ := h
  obtain ⟨hMZ, hB', K, hK, hKl⟩ := hZ
  have := hB'.toLocallyLinear
  have hb : H.toMonoidalHomomorphismData.toPseudofunctor.IsBiequivalence := he.isBiequivalence
  have := hb.2
  obtain ⟨E⟩ := Pseudofunctor.nonempty_ends hb
    K.toMonoidalHomomorphism.toMonoidalHomomorphismData.toPseudofunctor
  obtain ⟨E₀⟩ := Pseudofunctor.nonempty_ends hb (Pseudofunctor.id M')
  exact ⟨hMZ, hB, liftCentralHomomorphism (H := H.toMonoidalHomomorphismData) H.hta1 H.hta2 E,
    isDrinfeldCentre_lift (H := H.toMonoidalHomomorphismData) H.hta1 H.hta2 E E₀ hK,
    E.isLinear_lift k hl hKl⟩

end Linear

end HigherFusion

end
