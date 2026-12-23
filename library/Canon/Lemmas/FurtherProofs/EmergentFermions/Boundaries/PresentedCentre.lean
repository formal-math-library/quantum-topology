/-
The Drinfeld centre of a presented fusion 2-category is marked.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundaries.MarkedCentre
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.UnitFermion

/-!
# Marked centres of presented 2-categories

The simple objects of a fusion 2-category that the delooping of an Ising category presents form a
group, and its unit has a fermion. So its Drinfeld centre maps to the marked objects.

* `FurtherProofs.EmergentFermions.FermionDatum.Presentation.exists_isFermion`
* `FurtherProofs.EmergentFermions.FermionDatum.Presentation.exists_isMarkedCentre`
-/

universe w₁ w₂ v₀ v₁ v₂ u₀ u₁ u₂

open CategoryTheory Bicategory MonoidalCategory HigherFusion FarTopology.Fusion
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace FurtherProofs.EmergentFermions.FermionDatum.Presentation

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {P : LineCrossing F} {d : FermionDatum} {D : Type u₂} [Bicategory.{w₂, v₂} D]
  {MD : MonoidalBicategory D} [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)]
  (p : d.Presentation P MD)

/-- The tensor product of two presented objects is presented by the product of the elements. -/
def mul (a b : d.group) :
    MD.tensorObj (p.functor.obj ⟨a⟩) (p.functor.obj ⟨b⟩) ⟶ p.functor.obj ⟨a * b⟩ :=
  p.χ.hom.app (⟨a⟩, ⟨b⟩)

variable [TensorCat.IsFusion ℂ M]

include p in
/-- The unit of a presented fusion 2-category has a fermion. -/
theorem exists_isFermion (hF : F.IsIsing) (hD : IsFusionTwoCategory ℂ MD) :
    ∃ s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit, IsFermion s ∧
      ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s) := by
  have := hD.isLinear.toLocallyLinear
  have : ∀ a b, (p.homomorphism.toPseudofunctor.mapFunctor a b).IsEquivalence :=
    p.isEquivalence_mapFunctor
  obtain ⟨S, hS, hS', h⟩ := exists_hasPointParticles_of_homomorphism hF d.ne_one
    (MB := d.monoidal P) rfl hD p.homomorphism ⟨fun _ _ => ⟨p.locallyLinear.map₂_add _ _⟩,
      fun _ _ => ⟨fun η r => p.locallyLinear.map₂_smul r η⟩⟩
  exact exists_isFermion_of_hasPointParticles h hS hS'

variable {Z : Type u₁} [Bicategory.{w₁, v₁} Z] {MZ : MonoidalBicategory Z}
  [∀ a b : Z, Preadditive (a ⟶ b)] [∀ a b : Z, Linear ℂ (a ⟶ b)]
  {Br : BraidedMonoidalBicategory MZ.toTensorAssociator MZ.pentagonator MZ.associahedron
    MZ.tensorUnit MZ.twoUnitors}

/-- **The Drinfeld centre of a presented fusion 2-category is marked.** -/
theorem exists_isMarkedCentre (hF : F.IsIsing) (hD : IsFusionTwoCategory ℂ MD)
    {K : CentralHomomorphism Br MD} (hK : K.IsDrinfeldCentre)
    (hKl : K.toPseudofunctor.IsLinear ℂ) :
    ∃ (U : CentreUnit MD) (s : (unitBraided U).obj ⟶ (unitBraided U).obj)
      (μ : s ≫ s ≅ 𝟙 (unitBraided U).obj) (m : ∀ z, (EmergentFermions.marked μ).Mark (K.obj z)),
      IsMarkedCentre K p.mul μ m := by
  have := hD.isLinear.toLocallyLinear
  obtain ⟨U⟩ := (centreLaws_of_isFusionTwoCategory hD).exists_unit
  obtain ⟨s, hs, hs'⟩ := p.exists_isFermion hF hD
  obtain ⟨μ⟩ := hs.square
  obtain ⟨m, hm, hm'⟩ := exists_lifts_marked (U := U) μ K
  refine ⟨U, s, μ, m, hD, hK, hKl, inferInstance, fun g => ?_, fun X hX => ?_, ⟨p.unit.hom, _,
    ⟨p.unit.unit⟩, ⟨p.unit.counit⟩⟩, fun a b => ?_, hs.simple, hs.isEmpty_iso, hs.iso_of_simple,
    hs', hm, hm'⟩
  · have := p.isEquivalence_mapFunctor ⟨g⟩ ⟨g⟩
    have := (FermionDelooping.isFermion_loop hF d.ne_one
      (⟨g⟩ : FermionDelooping F d.involution)).simple_id
    exact (Simple.iff_of_iso (p.functor.mapId ⟨g⟩)).1
      (simple_obj (p.functor.mapFunctor ⟨g⟩ ⟨g⟩) (𝟙 _))
  · obtain ⟨x, hx⟩ := p.exists_equivalence X hX
    exact ⟨x.elt, hx⟩
  · let e := Bicategory.Equivalence.appEquivalence p.χ (⟨a⟩, ⟨b⟩)
    exact ⟨e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩

end FurtherProofs.EmergentFermions.FermionDatum.Presentation
