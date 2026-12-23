import Canon.DerivedGeometry.SimplicialQCoh
import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.HomologyEquivalence
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.DerivedGeometry.SimplicialModules.WeakEquivalenceTransport
import Canon.Lemmas.FurtherTheory.InfinityCat.LocalizationBaseChange.LocalAlong
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSections
import Canon.Lemmas.InfinityCat.CatTransfer.DescendedSegal
import Canon.Lemmas.InfinityCat.FamilyEdgeEquivalence
import Canon.Lemmas.InfinityCat.LocalizationProducts

/-!
# Sheaves as coCartesian sections over all points

Suppose that animated algebras are the localisation of simplicial algebras at the weak
equivalences.  Base change of modules along a weak equivalence is an equivalence, so the modules
over simplicial algebras descend to a family over animated algebras, and the quasi-coherent sheaves
on a prestack are the coCartesian sections of that family over all its points, not only over those
given by simplicial algebras.

## Main results

* `FurtherTheory.QCAffine.exists_descendedModules`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace FurtherTheory.QCAffine

variable {k : Type u} [CommRing k]

open SimplicialModuleTuple in
/-- Base change of tuples of modules along a weak equivalence of simplicial algebras is an
equivalence. -/
theorem isEquivalence_baseChange_of_weakEquivalence
    {σ : (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) _⦋1⦌}
    (hσ : nerveEdges (ProductDiagram.simplicialWeakEquivalences k) σ) {n : NFin.{u + 1} _⦋0⦌}
    {a b : ((nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1} :
      SSet.{u + 1}) _⦋0⦌} {e : Edge a b} (he : e.edge = (σ, NFin.{u + 1}.σ 0 n))
    {F : (fibre (simplicialModuleFamilyProj k) a : SSet.{u + 1}) ⟶
      fibre (simplicialModuleFamilyProj k) b}
    (hF : IsAssociatedFunctor (simplicialModuleFamilyProj k) e F) : IsEquivalence F :=
  (isCoCartesianFamily_simplicialModuleFamilyProj k).isEquivalence_transport
    (exists_isAssociatedFunctor_isEquivalence_simplicialModuleFamilyProj k
      (isHomologyEquivAlgebraHom_of_weakEquivalence hσ))
    (he.trans (congrArg (·, _) (ComposableArrows.mk₁_hom σ).symm)) hF

/-- **Sheaves on a prestack are the coCartesian sections, over all its points, of a family of
modules over animated algebras**, whose restriction to simplicial algebras is the given one. -/
theorem exists_descendedModules
    (hL : IsLocalizationAt (nerveEdges (ProductDiagram.simplicialWeakEquivalences k))
      (animatedAlgebras.ofSimplicialAlgebraFunctor k)) (Y : Prestack k) :
    ∃ (M N : SSet.{u + 1}) (q : M ⟶ animatedAlgebras k ⊗ NFin.{u + 1}) (t : N ⟶ M)
      (r : N ⟶ (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) ⊗ NFin.{u + 1})
      (Ψ : N ⟶ simplicialModuleFamily k)
      (D : (coCartesianSections q (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶ QCTensor Y)
      (E : (coCartesianSections q (Y.proj ▷ NFin.{u + 1}) : SSet.{u + 1}) ⟶
        coCartesianSections r (simplicialPointsOf.algebra Y ▷ NFin.{u + 1})),
      IsCoCartesianFibration q ∧
      IsPullback t r q (animatedAlgebras.ofSimplicialAlgebraFunctor k ▷ NFin.{u + 1}) ∧
      IsEquivalenceOver r (simplicialModuleFamilyProj k) Ψ ∧
      IsEquivalenceOver (coCartesianSectionsProj q (Y.proj ▷ NFin.{u + 1})) (qcProj Y) D ∧
      E ≫ (coCartesianSections r _).ι ≫ (ihom _).map t ▷ _ =
        (coCartesianSections q _).ι ≫
          (MonoidalClosed.pre ((simplicialPointsOf Y).ι ≫ fst _ _)).app M ▷ _ ∧
      D ≫ (QCTensor Y).ι = E ≫ (coCartesianSections r _).ι ≫ (ihom _).map Ψ ▷ _ := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_tensorObj (animatedAlgebras k) NFin.{u + 1}
  have := quasicategory_tensorObj
    (nerve (SimplicialObject (CommAlgCat.{u} k)) : SSet.{u + 1}) NFin.{u + 1}
  have hp := isCoCartesianFamily_simplicialModuleFamilyProj k
  obtain ⟨M, q, N, t, r, Ψ, hq, sq, hΨ⟩ := exists_descended_coCartesianFibration
    (isLocalizationAt_whiskerRight (B := NFin.{u + 1}) hL) hp.1
    (by rintro _ ⟨n, s, hs, rfl⟩ F hF; exact isEquivalence_baseChange_of_weakEquivalence hs rfl hF)
  have hrestrict : IsEquivalence (coCartesianSectionsRestrict q
      (Y.proj ▷ NFin.{u + 1}) ((simplicialPointsOf Y).ι ≫ fst _ _)) := by
    have h := isEquivalence_coCartesianSectionsRestrict_of_isLocalAlong (q := q)
      (χ := 𝟙 (animatedAlgebras k ⊗ NFin.{u + 1})) hq Y.proj
      ((simplicialPointsOf Y).ι ≫ fst _ _) fun z T =>
        LocalizationBaseChange.isLocalAlong_pullbackOverMap hL Y
          ⟨Over.mk (markedFamiliesProj q _ T), leftFibrations_markedFamiliesProj hq _ T⟩
    rwa [Category.comp_id] at h
  obtain ⟨E, D, hE, hD, hDe⟩ := exists_descendedSections (b := simplicialPointsOf.algebra Y)
    hp.1 hq sq hΨ (by ext d x; exact x.2) hrestrict
  exact ⟨M, N, q, t, r, Ψ, D, E, hq, sq, hΨ, hDe, hE, hD⟩

end FurtherTheory.QCAffine

end
