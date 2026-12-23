import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Isomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.UnitFermion

/-!
# Presented fusion 2-categories have a fermion

The data of a cocycle on a supergroup present fusion 2-categories. The point particles of these are
the unit and a fermion.

## Main results

* `FurtherProofs.EmergentFermions.FermionDatum.Presentation.hasPointParticles`
-/

universe w v₀ v u₀ u

open CategoryTheory Bicategory MonoidalCategory HigherFusion

namespace FurtherProofs.EmergentFermions

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F} {d : FermionDatum} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- The point particles of a presented fusion 2-category are the unit and a fermion. -/
theorem FermionDatum.Presentation.hasPointParticles (hF : F.IsIsing)
    (hD : IsFusionTwoCategory ℂ MD) (p : d.Presentation P MD) :
    HasPointParticles ℂ MD .fermionParity := by
  have (a b : FermionDelooping F d.involution) :
      (p.homomorphism.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    p.isEquivalence_mapFunctor a b
  have := hD.isLinear.toLocallyLinear
  obtain ⟨S, hS, h₂, h⟩ := exists_hasPointParticles_of_homomorphism hF d.ne_one (MB := d.monoidal P)
    rfl hD p.homomorphism ⟨fun _ _ => ⟨p.locallyLinear.map₂_add _ _⟩,
      fun _ _ => ⟨fun η r => p.locallyLinear.map₂_smul r η⟩⟩
  exact hasPointParticles_fermionParity hS h₂ h

end FurtherProofs.EmergentFermions
