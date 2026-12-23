import Canon.Lemmas.Bicategory.OverCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Points
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.Presentation
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.NontrivialFermion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Recognition.Anticommuting

/-!
# The fermion of a presented 2-category

In a monoidal 2-category that a delooping over an Ising category presents, a fermion of the unit
lies under that of the Ising category, because this is the only simple endomorphism beside the
identity.

## Main result

* `FurtherProofs.EmergentFermions.FermionDatum.Presentation.nonempty_over_loop`
-/

universe w v₀ v u₀ u

open CategoryTheory Bicategory

namespace FurtherProofs.EmergentFermions.FermionDatum

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {P : LineCrossing F} {d : FermionDatum} {D : Type u} [Bicategory.{w, v} D]
  [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}

/-- **A fermion of the unit lies under the fermion of the delooping.** -/
theorem Presentation.nonempty_over_loop (hF : F.IsIsing) (p : d.Presentation P MD)
    [Simple (𝟙 MD.tensorUnit.unit)] {e : MD.tensorUnit.unit ⟶ p.functor.obj ⟨1⟩}
    (he : Bicategory.IsEquivalence e) {s : MD.tensorUnit.unit ⟶ MD.tensorUnit.unit}
    (μ : s ≫ s ≅ 𝟙 MD.tensorUnit.unit)
    (hs : ∀ θ, (MD.tensorUnit.endSwap θ s s).hom = -𝟙 (s ≫ s)) :
    Nonempty (s ≫ e ≅ e ≫ p.functor.map (FermionDelooping.loop F ⟨1⟩)) := by
  have := p.isEquivalence_mapFunctor
  have hL := FermionDelooping.isFermion_loop hF d.ne_one (⟨1⟩ : FermionDelooping F d.involution)
  have := hL.simple_id
  obtain ⟨g, ⟨n⟩⟩ := p.functor.exists_over he s e
  have : Simple g := simple_of_isEquivalence
    (p.functor.isEquivalence_of_over he he ⟨s, ⟨μ.symm⟩, ⟨μ⟩⟩ n)
  obtain ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ := hL.iso_of_simple g this
  · obtain ⟨e', ⟨η⟩, -⟩ := he
    exact ((isEmpty_iso_of_endSwap ℂ hs).false ((ρ_ s).symm ≪≫ whiskerLeftIso s η ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso (n ≪≫ whiskerLeftIso e (p.functor.map₂Iso i ≪≫
        p.functor.mapId _) ≪≫ ρ_ e) e' ≪≫ η.symm)).elim
  · exact ⟨n ≪≫ whiskerLeftIso e (p.functor.map₂Iso i)⟩

end FurtherProofs.EmergentFermions.FermionDatum
