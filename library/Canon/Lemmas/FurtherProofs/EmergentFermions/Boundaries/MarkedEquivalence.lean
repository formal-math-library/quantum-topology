/-
The marked objects of two fusion 2-categories with the same Drinfeld centre are equivalent.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.BraidedImage
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesOdd
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.CentralizesUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.DenseEquivalence
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.DenseImages
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MarkedCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.OddImage

/-!
# Equivalences of marked objects

Let two fusion 2-categories with a fermion have the same Drinfeld centre, and let its point particles
be those of a supergroup with fermions. The images of the centre are dense in the marked objects of
both, with the same 2-morphisms. So the marked objects are equivalent over the centre, and the odd
objects correspond up to the objects that are not equivalent to them but have a 1-morphism to them.

## Main results

* `FurtherProofs.EmergentFermions.IsMarkedCentre.exists_marked_homomorphism`
* `FurtherProofs.EmergentFermions.IsMarkedCentre.exists_marked_equivalence`
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory Limits HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.IsMarkedCentre

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)]
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {D : Type u₂} [Bicategory.{w₂, v₂} D] {MD : MonoidalBicategory D}
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)]
  {K : CentralHomomorphism Br MD} {Γ : Type} [Group Γ] {R : Γ → D}
  {p : ∀ a b, MD.tensorObj (R a) (R b) ⟶ R (a * b)} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}
  {m : ∀ z, (marked μ).Mark (K.obj z)} (h : IsMarkedCentre K p μ m)
  {S : FiniteSupergroup.{0}} (hS : S.IsFermionic) (hZ : HasPointParticles ℂ MZ S)

include h hS hZ

/-- The images of the centre are dense in the marked objects. -/
theorem exists_retract {a b : Z} (u : h.lifts.central.obj a ⟶ h.lifts.central.obj b) :
    ∃ f : a ⟶ b, Nonempty (Retract u (h.lifts.central.map f)) :=
  have := h.finite
  have := h.simple
  exists_retract_map_marked hS hZ h.isFusion h.isDrinfeldCentre h.isLinear h.simple_id
    h.exists_equivalence h.exists_unit p h.isEquivalence h.isEmpty_iso h.iso_of_simple h.lifts
    h.isMarkOf u

variable {D' : Type u₃} [Bicategory.{w₃, v₃} D'] {MD' : MonoidalBicategory D'}
  [∀ a b : D', Preadditive (a ⟶ b)] [∀ a b : D', Linear ℂ (a ⟶ b)]
  {K' : CentralHomomorphism Br MD'} {Γ' : Type} [Group Γ'] {R' : Γ' → D'}
  {p' : ∀ a b, MD'.tensorObj (R' a) (R' b) ⟶ R' (a * b)} {U' : CentreUnit MD'}
  {s' : (unitBraided U').obj ⟶ (unitBraided U').obj} {μ' : s' ≫ s' ≅ 𝟙 (unitBraided U').obj}
  {m' : ∀ z, (marked μ').Mark (K'.obj z)} (h' : IsMarkedCentre K' p' μ' m')

/-- **Two fusion 2-categories with the same centre have equivalent marked objects**, over the
centre. -/
theorem exists_marked_homomorphism :
    ∃ (Φ : MonoidalHomomorphism (marked μ).monoidal (marked μ').monoidal)
      (τ : h'.lifts.central.toPseudofunctor ⟶
        h.lifts.central.toPseudofunctor.comp Φ.toPseudofunctor),
      Φ.toPseudofunctor.IsLinear ℂ ∧ Φ.toPseudofunctor.IsBiequivalence ∧
        (∀ a, Bicategory.IsEquivalence (τ.app a)) ∧
          Nonempty (TensorOver (Descent.hom h.lifts.central) (Descent.hom h'.lifts.central)
            Φ.toMonoidalHomomorphismData τ) := by
  obtain ⟨β, hβ, hl⟩ := h.exists_comparison h' hZ
  exact ImageComparison.exists_monoidalHomomorphism (H := h.lifts.central.toMonoidalHomomorphism)
    (K := h'.lifts.central.toMonoidalHomomorphism)
    h.isFusionTwoCategory_marked h'.isFusionTwoCategory_marked
    (β := β.restrict h.lifts.toMonoidalLifts h'.lifts.toMonoidalLifts)
    (fun φ ψ c => Restriction.Cell.ext (hl _ _ c))
    (hβ.restrict h.lifts.toMonoidalLifts h'.lifts.toMonoidalLifts) (h.exists_retract hS hZ)
    (fun X hX => h.exists_hom_from_marked_image hX) (h'.exists_retract hS hZ)
    fun X hX => h'.exists_hom_from_marked_image hX

/-- **Two fusion 2-categories with the same centre have equivalent marked objects.** The odd object
has a nonzero 1-morphism to the image of the odd object. Every half-braided object over this image
that centralizes the centre is an image of the odd object with its half-braiding. -/
theorem exists_marked_equivalence :
    ∃ Φ : MonoidalHomomorphism (marked μ).monoidal (marked μ').monoidal,
      Φ.toPseudofunctor.LocallyLinear ℂ ∧ Φ.toPseudofunctor.IsBiequivalence ∧
      (∃ y : oddObject μ' h'.isFusion.isLinear ⟶ Φ.obj (oddObject μ h.isFusion.isLinear),
        ¬ IsZero y) ∧
      ∀ (n : HalfBraided (marked μ').monoidal)
        (y : n.obj ⟶ Φ.obj (oddObject μ h.isFusion.isLinear)),
        Centralizes h'.lifts.central n → Bicategory.IsEquivalence y →
          IsBraidedImage Φ.toMonoidalHomomorphismData (oddBraided μ h.isFusion.isLinear) n := by
  obtain ⟨Φ, τ, hl, hΦ, hτ, ⟨T⟩⟩ := h.exists_marked_homomorphism hS hZ h'
  have := h'.finite
  have : ∀ a b, (Φ.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a b).IsEquivalence := hΦ.2
  have hD := h'.isFusionTwoCategory_marked
  have := hD.isLinear.toLocallyLinear
  have hcov := exists_cover_of_points hD.isFiniteSemisimpleTwoCategory fun X hX =>
    h'.exists_hom_from_marked_image hX
  have hX := centralizes_oddBraided h.isFusion.isLinear h.lifts
    (centralizes_unitBraided h.isFusion U K)
  have := hl.additive
  have := hl.linear
  refine ⟨Φ, ⟨fun _ _ => (Φ.mapFunctor _ _).map_add, fun r η => (Φ.mapFunctor _ _).map_smul r η⟩,
    hΦ, ?_, fun n y hn hy => isBraidedImage_of_equivalence T Φ.hta1 hΦ hD.isLinear hcov
      (h'.exists_retract hS hZ) hτ hX hn hy⟩
  obtain ⟨_, -, hn⟩ := exists_braidedImage_centralizes T Φ.hta1 hΦ hD.isLinear hcov
    (h'.exists_retract hS hZ) hτ hX (.id _)
  exact exists_hom_image_oddObject h'.lifts (Φ := Φ.toMonoidalHomomorphismData) h.isFusion
    h'.isFusion h'.isDrinfeldCentre h'.simple_id h'.exists_equivalence h'.exists_unit p'
    h'.isEquivalence h.endSwap h.iso_of_simple hn (.id _)

end FurtherProofs.EmergentFermions.IsMarkedCentre
