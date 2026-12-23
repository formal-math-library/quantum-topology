import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTensorColimits
import Canon.Bridge.Proofs.InfinityCat.PresentableAlgebras.SiftedAlgebras
import Canon.Bridge.Proofs.InfinityCat.PresentablyMonoidalOfColimits
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraFamilyFibre

/-!
# Sifted colimits of algebras over one semifree algebra

The modules over a semifree algebra are presentably symmetric monoidal, so the algebras of the
family over it have small sifted colimits, computed on underlying modules (Lurie, *Higher
algebra*, Corollary 3.2.3.2).

## Main results

* `LanglandsSpectral.isPresentablySymmetricMonoidal_modProj`.
* `LanglandsSpectral.algebraFamilyFibre_siftedColimits`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] (R : {R : CommDGAlgCat.{u} k // IsSemifree R})

/-- The modules over a semifree algebra are presentably symmetric monoidal. -/
theorem isPresentablySymmetricMonoidal_modProj :
    SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{u}
      (⟨_, modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩ :
        SymmetricMonoidalInfinityCategory.{u + 1}) := by
  obtain ⟨h, hp⟩ := exists_isPresentable_moduleCategory R
  let C : SymmetricMonoidalInfinityCategory.{u + 1} :=
    ⟨_, modProj (algebraVertex R), isSymmetricMonoidal_modProj R⟩
  have : Quasicategory (underlying C.proj : SSet.{u + 1}) := h
  exact C.isPresentablySymmetricMonoidal_of_compatible hp fun K hK =>
    isCompatibleWithColimitsOfShape_modProj R K hK

/-- **The algebras over a semifree algebra have small sifted colimits, computed on underlying
modules.** -/
theorem algebraFamilyFibre_siftedColimits {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n))
    (hs : IsSifted L) :
    HasColimitsOfShape L
        (fibre (algebraFamilyProj k) (algebraVertex R) : SSet.{u + 1}) ∧
      PreservesColimitsOfShape L ((algebraFamilyFibreIso (algebraVertex R)).hom ≫
        commutativeAlgebraForget (modProj (algebraVertex R))) := by
  obtain ⟨h₁, h₂⟩ := commutativeAlgebras_siftedColimits
    (isPresentablySymmetricMonoidal_modProj R) hL hs
  let Φ := algebraFamilyFibreIso (algebraVertex R)
  refine ⟨fun d => ?_, fun h x hh => ?_⟩
  · obtain ⟨h, x, h₀, hh⟩ := h₁ (d ≫ Φ.hom)
    refine ⟨_, _, ?_, preservesColimitsOfShape_of_isIso Φ.inv h x hh⟩
    rw [← Category.assoc, h₀, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · have e := h₂ _ _ (preservesColimitsOfShape_of_isIso Φ.hom h x hh)
    rw [Category.assoc] at e
    exact e

end LanglandsSpectral

end
