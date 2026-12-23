import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA1
import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA2
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist
import Canon.Lemmas.FurtherNotions.Presemisimple.SimpleIdentity
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationHomomorphism

/-!
# Presentations from monoidal homomorphisms

A monoidal homomorphism from the delooping of a datum whose functors on categories of 1-morphisms
are equivalences, and whose image has all simple objects, presents its target. So presentations can
be carried along monoidal equivalences.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDatum.Presentation.ofHomomorphism`
-/

universe w w' v₀ v v' u₀ u u'

open CategoryTheory Bicategory MonoidalCategory

noncomputable section

namespace FurtherProofs.EmergentFermions.FermionDatum.Presentation

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {P : LineCrossing F} {d : FermionDatum}
  {D : Type u} [Bicategory.{w, v} D] [∀ a b : D, Preadditive (a ⟶ b)]
  [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}
  {D' : Type u'} [Bicategory.{w', v'} D'] [∀ a b : D', Preadditive (a ⟶ b)]
  [∀ a b : D', Linear ℂ (a ⟶ b)] {MD' : MonoidalBicategory D'}

/-- A monoidal homomorphism that presents its target. -/
def ofHomomorphism (H : MonoidalHomomorphism (d.monoidal P) MD)
    (h : ∀ x y, (H.mapFunctor x y).IsEquivalence) (hl : H.toPseudofunctor.LocallyLinear ℂ)
    (hs : ∀ X : D, Simple (𝟙 X) → ∃ x, Nonempty (Bicategory.Equivalence X (H.obj x))) :
    d.Presentation P MD where
  functor := H.toPseudofunctor
  isEquivalence_mapFunctor := h
  locallyLinear := hl
  χ := H.χ
  ω := H.ω
  ω_naturality := H.ω_naturality
  hta1 := H.hta1
  unit := H.ι
  exists_equivalence := hs

theorem isImage_ofHomomorphism {H : MonoidalHomomorphism (d.monoidal P) MD}
    (h : ∀ x y, (H.mapFunctor x y).IsEquivalence) (hl : H.toPseudofunctor.LocallyLinear ℂ)
    (hs : ∀ X : D, Simple (𝟙 X) → ∃ x, Nonempty (Bicategory.Equivalence X (H.obj x)))
    {a : FermionDelooping F d.involution} {z : D}
    {X : BraidingCells (d.monoidal P).toTensorAssociator a}
    {Z : BraidingCells MD.toTensorAssociator z} :
    X.IsImage (ofHomomorphism H h hl hs).homomorphism.toMonoidalHomomorphismData Z ↔
      X.IsImage H.toMonoidalHomomorphismData Z :=
  Iff.rfl

/-- Presentations can be carried along monoidal equivalences. -/
theorem exists_along (p : d.Presentation P MD) (Φ : MonoidalHomomorphism MD MD')
    (hl : Φ.toPseudofunctor.LocallyLinear ℂ) (hΦ : Φ.toPseudofunctor.IsBiequivalence) :
    ∃ q : d.Presentation P MD', ∀ {a : FermionDelooping F d.involution} {z : D'}
      (X : BraidingCells (d.monoidal P).toTensorAssociator a)
      (Z : BraidingCells MD'.toTensorAssociator z),
      X.IsImage (SymBicatComp.compMonoidal p.homomorphism.toMonoidalHomomorphismData
        Φ.toMonoidalHomomorphismData) Z → X.IsImage q.homomorphism.toMonoidalHomomorphismData Z := by
  let H : MonoidalHomomorphism (d.monoidal P) MD' := .ofData
    (SymBicatComp.compMonoidal p.homomorphism.toMonoidalHomomorphismData
      Φ.toMonoidalHomomorphismData)
    (MonoidalHomomorphismData.compMonoidal_hta1 _ _ p.homomorphism.hta1 Φ.hta1)
    (MonoidalHomomorphismData.compMonoidal_hta2 _ _ p.homomorphism.hta2 Φ.hta2)
  have h (x y : FermionDelooping F d.involution) : (H.mapFunctor x y).IsEquivalence :=
    have := p.isEquivalence_mapFunctor x y
    have := hΦ.2 (p.functor.obj x) (p.functor.obj y)
    inferInstanceAs (p.functor.mapFunctor x y ⋙ Φ.mapFunctor _ _).IsEquivalence
  have hl' : H.toPseudofunctor.LocallyLinear ℂ :=
    ⟨fun η θ => (congrArg Φ.map₂ (p.locallyLinear.map₂_add η θ)).trans (hl.map₂_add _ _),
      fun r η => (congrArg Φ.map₂ (p.locallyLinear.map₂_smul r η)).trans (hl.map₂_smul _ _)⟩
  have hs (X : D') (hX : Simple (𝟙 X)) :
      ∃ x, Nonempty (Bicategory.Equivalence X (H.obj x)) := by
    obtain ⟨Y, ⟨e⟩⟩ := hΦ.1 X
    have := hΦ.2 Y Y
    have hY := (FurtherNotions.Presemisimple.simple_id_iff_of_equivalent
      ⟨e.hom, e.inv, ⟨e.unit⟩, ⟨e.counit⟩⟩).2 hX
    obtain ⟨x, ⟨e'⟩⟩ := p.exists_equivalence Y ((simple_obj_iff (Φ.mapFunctor Y Y) _).1
      ((Simple.iff_of_iso (Φ.mapId Y)).2 hY))
    have he : Bicategory.IsEquivalence e.inv := ⟨e.hom, ⟨e.counit.symm⟩, ⟨e.unit.symm⟩⟩
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := he.comp
      (isEquivalence_map Φ.toPseudofunctor ⟨e'.inv, ⟨e'.unit⟩, ⟨e'.counit⟩⟩)
    exact ⟨x, ⟨.mkOfAdjointifyCounit η ε⟩⟩
  refine ⟨ofHomomorphism H h hl' hs, fun X Z hX => ?_⟩
  rw [isImage_ofHomomorphism]
  exact hX

end FurtherProofs.EmergentFermions.FermionDatum.Presentation
