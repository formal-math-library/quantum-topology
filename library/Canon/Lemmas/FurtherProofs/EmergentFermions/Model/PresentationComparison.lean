import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationOfHomomorphism

/-!
# Presentations along comparisons of data

Let cochains compare two data of fusion 2-categories with a fermion. Then the functor between their
deloopings that relabels the objects is monoidal. So every presentation by the second delooping
gives one by the first, with the same images of half-braidings.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDatum.Presentation.comap`
-/

universe w v₀ v u₀ u

open CategoryTheory Bicategory MonoidalCategory

noncomputable section

namespace FurtherProofs.EmergentFermions.FermionDatum.Presentation

open SymBicatComp (compMonoidal)

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  {P : LineCrossing F} {d d' : FermionDatum} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- **Presentations pass along comparisons of data.** -/
def comap (E : d.Comparison d') (p : d'.Presentation P MD) : d.Presentation P MD :=
  ofHomomorphism
    (.ofData (compMonoidal (E.homomorphism P).toMonoidalHomomorphismData
        p.homomorphism.toMonoidalHomomorphismData)
      (MonoidalHomomorphismData.compMonoidal_hta1 _ _ (E.homomorphism P).hta1 p.homomorphism.hta1)
      (MonoidalHomomorphismData.compMonoidal_hta2 _ _ (E.homomorphism P).hta2 p.homomorphism.hta2))
    (fun x y =>
      have := FermionDelooping.isEquivalence_mapFunctor_relabel (F := F) (φ := E.equiv.toMonoidHom)
        (hφ := E.map_involution) E.equiv.injective x y
      have := p.isEquivalence_mapFunctor
      inferInstanceAs ((FermionDelooping.relabel F E.equiv.toMonoidHom
        E.map_involution).mapFunctor x y ⋙ p.functor.mapFunctor _ _).IsEquivalence)
    ⟨fun _ _ => p.locallyLinear.map₂_add _ _, fun _ _ => p.locallyLinear.map₂_smul _ _⟩
    fun X hX => by
      obtain ⟨⟨x⟩, hx⟩ := p.exists_equivalence X hX
      obtain ⟨k, rfl⟩ := E.equiv.surjective x
      exact ⟨⟨k⟩, hx⟩

end FurtherProofs.EmergentFermions.FermionDatum.Presentation

end
