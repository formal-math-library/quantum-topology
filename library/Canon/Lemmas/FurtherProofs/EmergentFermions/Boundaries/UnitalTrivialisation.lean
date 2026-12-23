/-
Trivialisations of central homomorphisms at units of the centre.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.NeutralHom
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.TrivialisationTransfer
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.LeftUnitorsOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Marked.UnitProducts

/-!
# Unital trivialisations

A trivialisation of a central homomorphism at a unit of the centre is unital when it is its own
product. If there is one at some unit of the centre, then there is one at every unit, and so along
monoidal equivalences.

* `FurtherProofs.EmergentFermions.Trivialisation.IsUnital`: unital trivialisations.
* `FurtherProofs.EmergentFermions.Trivialisation.IsUnital.exists_isUnital`: any other unit.
* `FurtherProofs.EmergentFermions.Trivialisation.exists_isUnital_of_areMonoidallyEquivalent`
-/

universe w w₀ w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open CategoryTheory.Bicategory.MonoidalHomomorphismData
open FarTopology.Fusion.CentralHomomorphism (toHalfBraided)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.Trivialisation

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {Z : Type u₀} [Bicategory.{w₀, v₀} Z] {MZ : MonoidalBicategory Z}
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- A trivialisation at a unit of the centre is **unital** when it is its own product. -/
def IsUnital {K : CentralHomomorphism Br MB} (U : CentreUnit MB)
    (t : Trivialisation K (unitBraided U)) : Prop :=
  ∀ b, Multiply (X := (toHalfBraided K).obj b) (Y := unitBraided U) (Y' := unitBraided U)
    (W := unitBraided U) (U.left U.braiding (K.obj b)) (t.iso b) (t.iso b) (t.iso b)

/-- Unital trivialisations at one unit of the centre give unital ones at every other unit. -/
theorem IsUnital.exists_isUnital (L : CentreLaws MB) {K : CentralHomomorphism Br MB}
    {U : CentreUnit MB} {t : Trivialisation K (unitBraided U)} (ht : t.IsUnital U)
    (V : CentreUnit MB) : ∃ t' : Trivialisation K (unitBraided V), t'.IsUnital V := by
  obtain ⟨f, ⟨g, ⟨η⟩, ⟨ε⟩⟩, ⟨i⟩⟩ := L.exists_unitHom U V
  let r : PointRetraction (unitBraided U) (unitBraided V) := ⟨f, g, ε.inv, ε.hom, ε.inv_hom_id⟩
  choose u hu h using fun b => L.exists_isCentralTrivialisation_of_point r (t.central b)
    (squareComm_squareAfter_of_iso η squareComm_squareAfter_id)
  obtain ⟨t', rfl⟩ := t.exists_iso_eq_of_point L.toTensorLaws r hu h
  exact ⟨t', fun b => Multiply.of_retract L.toTensorLaws (L.isEquivalence_unitAct U _)
    (L.isEquivalence_unitAct V _) r (.ofIso i) (h b) (h b) (h b) (ht b)⟩

/-- **Unital trivialisations, along monoidal equivalences.** If all central homomorphisms into `B`
have unital trivialisations, so do those into an equivalent monoidal bicategory. -/
theorem exists_isUnital_of_areMonoidallyEquivalent {B' : Type u₂} [Bicategory.{w₂, v₂} B']
    {MB' : MonoidalBicategory B'} (k : Type w) [Field k]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
    [∀ a b : B', Preadditive (a ⟶ b)] [∀ a b : B', Linear k (a ⟶ b)]
    (h : AreMonoidallyEquivalent k MB MB') (L : CentreLaws MB) {U₀ : CentreUnit MB}
    (h₀ : ∀ K : CentralHomomorphism Br MB, ∃ t : Trivialisation K (unitBraided U₀), t.IsUnital U₀)
    (K : CentralHomomorphism Br MB') (U : CentreUnit MB') :
    ∃ t : Trivialisation K (unitBraided U), t.IsUnital U := by
  obtain ⟨H', -, he⟩ := h
  let H := H'.toMonoidalHomomorphismData
  have hH : H.HTA1 MB MB' := H'.hta1
  have hH' : H.HTA2 MB MB' := H'.hta2
  have hb : H.toPseudofunctor.IsBiequivalence := he.isBiequivalence
  have := hb.2
  obtain ⟨E⟩ := Pseudofunctor.nonempty_ends hb (Descent.hom K).toPseudofunctor
  obtain ⟨E₀⟩ := Pseudofunctor.nonempty_ends hb (Pseudofunctor.id B')
  have hι := isEquivalence_ι H
  have nU := squaresNatural_pull hι U.braiding
  have mU := squaresMonoidal_pull hι U.braiding
  let V := pullCentreUnit E₀ hH U hH'
  obtain ⟨t₀, h₀⟩ := h₀ (liftCentralHomomorphism hH hH' E)
  obtain ⟨t, ht⟩ := h₀.exists_isUnital L V
  obtain ⟨t', ht'⟩ := exists_over hH hH' E E₀ hι nU mU (Y := unitBraided V) (Y' := unitBraided U) t
  have hc := cellsOver_leftOver_of_squares E₀ hH hH' U hι (g := V.braiding) (g' := U.braiding) nU mU
  exact ⟨t', fun b => (multiply_iff (hc (E.app b) (E.isEquivalence b)) (ht' b) (ht' b) (ht' b)
    (E.isEquivalence b) hι hι hι (squaresNatural_lift hH E b) (squaresMonoidal_lift hH E b)).2
    (ht b)⟩

end FurtherProofs.EmergentFermions.Trivialisation
