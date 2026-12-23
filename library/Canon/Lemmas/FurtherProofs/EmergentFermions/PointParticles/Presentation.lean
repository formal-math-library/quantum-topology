import Canon.Lemmas.FurtherProofs.EmergentFermions.Cocycle.Classes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.SimpleCover
import Canon.Lemmas.FurtherProofs.EmergentFermions.Matching.Carrier
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Presentation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Unit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.ModelSigns
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CentralActions
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Gauged
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Transfer
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.UnitFermion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Units.Coherence

/-!
# The point particles of the centre of a fusion 2-category with a fermion

A fusion 2-category that the delooping of a fermion presents has a supergroup: its elements are the
objects of the delooping, and the signs of the associator change their product. The point particles
of the centre are the representations of this supergroup.

## Main results

* `FurtherProofs.EmergentFermions.hasPointParticles_of_model`: for any monoidal structure on the
  delooping.
* `FurtherProofs.EmergentFermions.hasPointParticles_of_presentation`: for the data of a cocycle on
  a supergroup.
-/

universe w₁ w v₁ v u₁ u

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion MonoidalCategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {D : Type u₁} [Bicategory.{w₁, v₁} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D} {S : FiniteSupergroup.{0}}

open FermionDelooping in
/-- The point particles of the centre of a fusion 2-category into which a monoidal structure on the
delooping of a fermion embeds. -/
theorem hasPointParticles_of_model (hF : F.IsIsing) {K : Type} [Group K] {c : CentralInvolution K}
    (hc : c.elt ≠ 1)
    {a : Bicategory.Equivalence (tensorLeftAssoc (StepDelooping.tensor (F.steps c)))
      (tensorRightAssoc (StepDelooping.tensor (F.steps c)))} {b : K → K → ZMod 2}
    (ha : AssociatorSigns a 0 0 fun k l _ => b k l)
    {MB : MonoidalBicategory (FermionDelooping F c)}
    (hMB : MB.toTensorAssociator = withAssociator a) (hD : IsFusionTwoCategory ℂ MD)
    (H : MonoidalHomomorphism MB MD)
    (he : ∀ a b, (H.toPseudofunctor.mapFunctor a b).IsEquivalence)
    (hl : H.toPseudofunctor.IsLinear ℂ)
    (hH : ∀ z : D, ∃ c : ObjectCover H.obj z, ∑ i, c.part i = 𝟙 (𝟙 z)) (φ : S.carrier ≃ K)
    (hφ : ∀ g h, φ (g * h) = c.shift (b (φ g) (φ h)) (φ g * φ h))
    (hu : ∀ g, φ (S.parity * g) = c.elt * φ g) {A : TopologicalOrder}
    (hA : IsLinearDrinfeldCentre A.braiding ℂ MD) : HasPointParticles ℂ A.monoidal S := by
  obtain ⟨S₂, hS₂, hS₂', h₂⟩ := exists_hasPointParticles_of_homomorphism hF hc hMB hD H hl
  refine hasPointParticles_of_equivariantization hD hS₂ hS₂' h₂ hA fun X ⟨e, h⟩ => ?_
  have he' : Bicategory.IsEquivalence (e ≫ H.ι.hom) := h.comp ⟨_, ⟨H.ι.unit⟩, ⟨H.ι.counit⟩⟩
  have : ∀ a b, (H.toMonoidalHomomorphismData.toPseudofunctor.mapFunctor a b).IsEquivalence := he
  exact exists_equivariantization_of_cover (H := H.toMonoidalHomomorphismData) ℂ hD.isLinear hH he'
    X.braiding hl H.hta1 (exists_equivariantization hF hc ha hMB
      ⟨_, pullHalfBraiding (H := H.toMonoidalHomomorphismData) he' X.braiding H.hta1⟩ φ hφ hu)

/-- **The point particles of the centre** of a fusion 2-category that the data of a cocycle on a
supergroup present are the representations of the supergroup. -/
theorem hasPointParticles_of_presentation (hF : F.IsIsing) {γ : S.carrier → S.carrier → ZMod 2}
    (x : GroupCocycle S γ) {P : LineCrossing F} {d : FermionDatum}
    (hd : Matches x.val d.cochain d.scalar) (hD : IsFusionTwoCategory ℂ MD)
    (p : d.Presentation P MD) (A : TopologicalOrder)
    (hA : IsLinearDrinfeldCentre A.braiding ℂ MD) : HasPointParticles ℂ A.monoidal S := by
  obtain ⟨φ, hφ, hu⟩ := hd.exists_carrier_equiv x.isInvariant
  let MB := monoidalOfUnit (d.associahedron P) (FermionDelooping.tensorUnit P d.cochain)
  let H : MonoidalHomomorphism MB MD :=
    homomorphismOfTensor (MB := MB) p.χ p.unit p.ω p.ω_naturality p.hta1
  have := hD.isLinear.toLocallyLinear
  exact hasPointParticles_of_model hF d.ne_one
    (FermionDelooping.associatorSigns_tensorAssociator P d.cochain) (MB := MB) rfl hD H
    p.isEquivalence_mapFunctor ⟨fun _ _ => ⟨p.locallyLinear.map₂_add _ _⟩,
      fun _ _ => ⟨fun η r => p.locallyLinear.map₂_smul r η⟩⟩
    (exists_cover_of_simple hD.isFiniteSemisimpleTwoCategory p.exists_equivalence) φ hφ hu hA

end FurtherProofs.EmergentFermions
