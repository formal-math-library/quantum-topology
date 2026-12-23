/-
The Drinfeld centre from the odd pair of the marked objects.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MarkedCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.PairCentralizer
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.SimplePair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.TrivialisationUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.NeutralCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.PairCentralizer

/-!
# The Drinfeld centre from the odd pair

The Drinfeld centre of a fusion 2-category with a fermion is the centralizer of the odd pair among
its marked objects. So two such fusion 2-categories have the same centre when their marked objects
are equivalent and the odd pairs correspond up to a simple 1-morphism that absorbs the fermions.

## Main results

* `FurtherProofs.EmergentFermions.centreLaws_full`
* `FurtherProofs.EmergentFermions.IsMarkedCentre.exists_isCentralizer`
* `FurtherProofs.EmergentFermions.IsMarkedCentre.isLinearDrinfeldCentre_of_hom`
-/

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)

namespace FurtherProofs.EmergentFermions

/-- If all objects of a fusion 2-category have marks, then the marked objects with all 1-morphisms
obey the laws of the Drinfeld centre. -/
theorem centreLaws_full {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] (hD : IsFusionTwoCategory ℂ MD)
    {R : Restriction MD} (hR : ∀ y, Nonempty (R.Mark y)) : CentreLaws R.full.monoidal :=
  have := hD.isLinear.toLocallyLinear
  centreLaws_of_areMonoidallyEquivalent ℂ (areMonoidallyEquivalent_symm ℂ
    (R.areMonoidallyEquivalent_full ℂ fun y => (hR y).some)) (centreLaws_of_isFusionTwoCategory hD)

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)]
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)]
  {K : CentralHomomorphism Br MD} {Γ : Type} [Group Γ] {R : Γ → D}
  {p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}
  {m : ∀ z, (marked μ).Mark (K.obj z)}

/-- **The Drinfeld centre is the centralizer of the odd pair**, and its half-braidings join the
trivialisations. -/
theorem IsMarkedCentre.exists_isCentralizer (h : IsMarkedCentre K p μ m)
    (L : TensorLaws (marked μ).monoidal) :
    ∃ t : (markedPair μ h.isFusion.isLinear h.endSwap L).NeutralHomomorphism h.lifts.central,
      (∀ b, (MarkedBraiding.restrictedExtension (h.lifts.admits b)).Joins
        (X := (toHalfBraided h.lifts.central).obj b) (h₀ := admits_unitBraiding μ)
        (h₁ := admits_oddObject μ h.isFusion.isLinear) (t.unit.iso b) (t.odd.iso b)) ∧
        t.IsCentralizer := by
  have := h.isFusion.isLinear.toLocallyLinear
  have hi (a b : D) : IsIdempotentComplete (a ⟶ b) :=
    have := (h.isFusion.isFiniteSemisimpleTwoCategory.isFiniteSemisimple a b).1
    inferInstance
  obtain ⟨t, ht⟩ := Trivialisation.exists_isUnital h.isFusion K U
  obtain ⟨t, ht⟩ := exists_neutralHomomorphism h.isFusion.isLinear h.endSwap L h.lifts h.isMarkOf ht
  exact ⟨t, ht, isCentralizer_of_joins two_ne_zero hi
    (centreLaws_full h.isFusion h.nonempty_mark).toTensorLaws h.isDrinfeldCentre h.nonempty_mark ht⟩

variable {Z' : Type u₃} [Bicategory.{w₃, v₃} Z'] {MZ' : MonoidalBicategory Z'}
  [∀ a b : Z', Preadditive (a ⟶ b)] [∀ a b : Z', Linear ℂ (a ⟶ b)]
  {Br' : BraidedMonoidalBicategory MZ'.toTensorAssociator MZ'.pentagonator MZ'.associahedron
    MZ'.tensorUnit MZ'.twoUnitors} {D' : Type u₄} [Bicategory.{w₄, v₄} D']
  {MD' : MonoidalBicategory D'} [∀ a b : D', Preadditive (a ⟶ b)] [∀ a b : D', Linear ℂ (a ⟶ b)]
  {K' : CentralHomomorphism Br' MD'} {Γ' : Type} [Group Γ'] {R' : Γ' → D'}
  {p' : ∀ a b, MD'.tensorObj (R' a) (R' b) ⟶ R' (a * b)} {U' : CentreUnit MD'}
  {s' : (unitBraided U').obj ⟶ (unitBraided U').obj} {μ' : s' ≫ s' ≅ 𝟙 (unitBraided U').obj}
  {m' : ∀ z, (marked μ').Mark (K'.obj z)}

/-- **The Drinfeld centre from the odd pair.** If the odd pair of the marked objects of one fusion
2-category corresponds to that of another one, then both have the same Drinfeld centre. -/
theorem IsMarkedCentre.isLinearDrinfeldCentre_of_hom (h : IsMarkedCentre K p μ m)
    (h' : IsMarkedCentre K' p' μ' m') {L : TensorLaws (marked μ).monoidal}
    {L' : TensorLaws (marked μ').monoidal}
    {Φ : MonoidalHomomorphism (marked μ).monoidal (marked μ').monoidal}
    (hΦ : IsLinearBiequivalence ℂ Φ.toPseudofunctor) {N : OddPair L'}
    (hN : (markedPair μ h.isFusion.isLinear h.endSwap L).cells.IsImage Φ.toMonoidalHomomorphismData
      N.cells) (ψ : (markedPair μ' h'.isFusion.isLinear h'.endSwap L').Hom N)
    (hψ : Simple (TwoHalfBraiding.Hom.hom ψ.onOdd)) : IsLinearDrinfeldCentre Br' ℂ MD := by
  have := h.isFusion.isLinear.toLocallyLinear
  have hi (a b : D) : IsIdempotentComplete (a ⟶ b) :=
    have := (h.isFusion.isFiniteSemisimpleTwoCategory.isFiniteSemisimple a b).1
    inferInstance
  have hP' := h'.isFusionTwoCategory_marked
  have := hP'.isLinear.toLocallyLinear
  obtain ⟨t, ht, -⟩ := h.exists_isCentralizer L
  obtain ⟨t', -, hc'⟩ := h'.exists_isCentralizer L'
  have : ∀ a b, (Φ.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    hΦ.isEquivalence.isBiequivalence.2
  obtain ⟨t₁, hc₁⟩ := ψ.exists_isCentralizer hP'
    (isSimple_markedPair h'.isFusion μ' h'.endSwap L' h'.iso_of_simple)
    ((isSimple_markedPair h.isFusion μ h.endSwap L h.iso_of_simple).of_isImage
      (H := Φ.toMonoidalHomomorphismData) hN) hψ hc'
  obtain ⟨K₁, t₂, hK₁, hc₂⟩ := OddPair.exists_isCentralizer_of_isImage hc₁ hΦ hN
    (h'.lifts.isLinear_central h'.isLinear)
  exact isLinearDrinfeldCentre_of_areMonoidallyEquivalent ℂ
    ((marked μ).areMonoidallyEquivalent_full ℂ fun y => (h.nonempty_mark y).some)
    (isLinearDrinfeldCentre_full_of_isCentralizer two_ne_zero hi
      (centreLaws_full h.isFusion h.nonempty_mark).toTensorLaws h.isDrinfeldCentre h.nonempty_mark
      ht hc₂ hK₁)

end FurtherProofs.EmergentFermions
