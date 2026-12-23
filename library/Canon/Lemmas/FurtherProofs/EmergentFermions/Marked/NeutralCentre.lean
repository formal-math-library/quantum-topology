/-
The images of a Drinfeld centre among the marked objects are neutral.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.Neutral
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.UnitalTrivialisation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.MarkedPair
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.TransparentMark
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.RestrictedExtension
import Canon.Lemmas.FurtherProofs.EmergentFermions.Restriction.UnitExtension

/-!
# Neutral images among the marked objects

Let `K` be a central homomorphism to the marked objects for which the marks are those of the
half-braidings. A unital trivialisation of `K` makes it neutral for the odd pair of the marked
objects, since the odd object is the unit with another mark. The half-braidings of `K` join the
trivialisations at the two marks.

* `FurtherProofs.EmergentFermions.exists_neutralHomomorphism`
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)

namespace FurtherProofs.EmergentFermions

variable {D : Type u} [Bicategory.{w, v} D] {MD : MonoidalBicategory D} {U : CentreUnit MD}
  {s : (unitBraided U).obj ⟶ (unitBraided U).obj} {μ : s ≫ s ≅ 𝟙 (unitBraided U).obj}
  [∀ a b : D, Preadditive (a ⟶ b)] {k : Type*} [Field k] [∀ a b : D, Linear k (a ⟶ b)]
  {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors} {K : CentralHomomorphism Br MD}
  {m : ∀ z, (marked μ).Mark (K.obj z)}

/-- **The images of a central homomorphism are neutral** among the marked objects, and its
half-braidings join the trivialisations. -/
theorem exists_neutralHomomorphism (hD : MD.IsLinear k)
    (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s)) (L : TensorLaws (marked μ).monoidal)
    (hK : (marked μ).Lifts K m) (hm : ∀ z, IsMarkOf (K.halfBraiding z).squares (m z).1)
    {t : Trivialisation K (unitBraided U)} (ht : t.IsUnital U) :
    ∃ t' : (markedPair μ hD hs L).NeutralHomomorphism hK.central,
      ∀ b, (MarkedBraiding.restrictedExtension (hK.admits b)).Joins
        (X := (toHalfBraided hK.central).obj b) (h₀ := admits_unitBraiding μ)
        (h₁ := admits_oddObject μ hD) (t'.unit.iso b) (t'.odd.iso b) := by
  refine ⟨⟨t.restricted hK (admits_unitBraiding μ), t.restricted hK (admits_oddObject μ hD),
    fun b => ?_, fun b => ?_, fun b => ?_⟩, fun b => ?_⟩
  · obtain ⟨T, hT, hT'⟩ := ht b
    exact ⟨Restriction.iso T, Restriction.Cell.ext hT, Restriction.Cell.ext hT'⟩
  · obtain ⟨T, hT, hT'⟩ := ht b
    exact ⟨Restriction.iso T, Restriction.Cell.ext hT, Restriction.Cell.ext hT'⟩
  · obtain ⟨e, he⟩ := hm b
    have h := he.comp (squareComm_idNat_unit s (e.inv ≫ (t.iso b).hom))
    rw [Iso.hom_inv_id_assoc] at h
    exact Restriction.Cell.ext h
  · exact MarkedBraiding.squareComm_square_id (MarkedBraiding.ofHalfBraiding
      ((toHalfBraided hK.central).obj b).braiding) (marked μ).unitMark (t.iso b)

end FurtherProofs.EmergentFermions
