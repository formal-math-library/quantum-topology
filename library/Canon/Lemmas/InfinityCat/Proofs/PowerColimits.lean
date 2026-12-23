import Canon.Lemmas.FoundationalLemmas.GoodTypes.PreservesEquivalent
import Canon.Lemmas.HigherCat.Proofs.RowColimits
import Canon.Lemmas.InfinityCat.DeltaPowerEvaluation
import Canon.Lemmas.InfinityCat.FamilyTensor.ContractibleSections
import Canon.Lemmas.InfinityCat.Proofs.SiftedFibres
import Canon.Lemmas.InfinityCat.TransportNaturality
import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra

/-!
# Sifted colimits in the powers of a symmetric monoidal infinity-category

If a symmetric monoidal infinity-category is compatible with the colimits of a sifted shape, then
its powers over `N((Δⁿ)ᵒᵖ)` have these colimits in all fibres, and all functors associated to edges
of the base preserve them.

## Main results

* `InfinityCat.IsCompatibleWithColimitsOfShape.hasColimitsOfShape_fibre_deltaPower`
* `InfinityCat.IsCompatibleWithColimitsOfShape.preservesColimitsOfShape_deltaPower`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat

namespace InfinityCat

variable {V K : SSet.{u}} {q : V ⟶ NFin.{u}} {n : ℕ} {k : SegalGamma}

/-- A power of a coCartesian fibration over pointed finite sets has a trivial fibration onto a base
change of the fibration. -/
theorem exists_isPullback_deltaPower_rlp (hq : IsCoCartesianFibration q) (n : ℕ) (k : SegalGamma) :
    ∃ (Y : SSet.{u}) (t : Y ⟶ V) (π : Y ⟶ NDelta.{u} n) (g : NDelta.{u} n ⟶ NFin.{u})
      (e : (deltaPower q n k : SSet.{u}) ⟶ Y), IsPullback t π q g ∧
        e ≫ π = deltaPower.proj q n k ∧ (MorphismProperty.monomorphisms SSet.{u}).rlp e := by
  let g : NDelta.{u} n ⟶ NFin.{u} :=
    lift (SSet.const (nerveEquiv.symm (Under.mk (𝟙 (FinPtd.ofGamma.{u}.obj k))))) (𝟙 _) ≫
      gammaBase.{u} n k
  obtain ⟨e, h, he⟩ := exists_trivialFibration_deltaPower q hq k (IsPullback.of_hasPullback q g)
  exact ⟨_, _, _, g, e, IsPullback.of_hasPullback q g, h, he⟩

namespace IsCompatibleWithColimitsOfShape

variable [hsm : IsSymmetricMonoidal q] (hq : IsCompatibleWithColimitsOfShape K (𝟙 _) q)

include hq

/-- The fibres of the powers have the colimits of a shape with which the infinity-category is
compatible. -/
theorem hasColimitsOfShape_fibre_deltaPower (s : (NDelta.{u} n) _⦋0⦌) :
    HasColimitsOfShape K (fibre (deltaPower.proj q n k) s : SSet.{u}) := by
  obtain ⟨Y, t, π, g, e, sq, h, he⟩ :=
    exists_isPullback_deltaPower_rlp hsm.isCoCartesianFibration n k
  have := (hsm.isCoCartesianFibration.of_isPullback sq).1
  have := quasicategory_fibre π s
  exact ((hq.hasColimitsOfShape_fibre (g.app _ s)).of_iso
    (fibreIsoOfIsPullback sq s).symm).of_isEquivalence
      (FurtherNotions.isEquivalence_of_rlp (fibreMap_rlp h he s))

/-- The functors associated to the edges of the base preserve the colimits of a sifted shape with
which the infinity-category is compatible. -/
theorem preservesColimitsOfShape_deltaPower (hK : IsSifted K) {s s' : (NDelta.{u} n) _⦋0⦌}
    (f : Edge s s') {F : (fibre (deltaPower.proj q n k) s : SSet.{u}) ⟶
      fibre (deltaPower.proj q n k) s'} (hF : IsAssociatedFunctor (deltaPower.proj q n k) f F) :
    PreservesColimitsOfShape K F := by
  obtain ⟨Y, t, π, g, e, sq, h, he⟩ :=
    exists_isPullback_deltaPower_rlp hsm.isCoCartesianFibration n k
  have hπ := hsm.isCoCartesianFibration.of_isPullback sq
  have := hπ.1
  have := quasicategory_fibre π s
  have := quasicategory_fibre π s'
  obtain ⟨G, hG⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration
    hsm.isCoCartesianFibration (f.map g)
  have hE (v) := FurtherNotions.isEquivalence_of_rlp (fibreMap_rlp h he v)
  have hn := hF.areNaturallyEquivalent_comp_fibreMap hπ e h (fun a ha =>
    (isCoCartesianEdge_comp_iff_of_rlp he π a).1 (h ▸ ha)) (hG.of_isPullback sq f)
  intro c x hc
  have h₁ := (hE s).isColimitCocone_comp_iff hc.1
  have h₂ := (hq.preservesColimitsOfShape_associatedFunctor hK _ hG).iso_comp_iso
    (fibreIsoOfIsPullback sq s) (fibreIsoOfIsPullback sq s').symm _ _ (h₁.2 hc)
  refine ((hE s').isColimitCocone_comp_iff (ι₁_comp_comp_eq_const F hc.1)).1 ?_
  have h₃ := (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hn hc.1).2
  simp only [← Category.assoc] at h₂ h₃ ⊢
  exact h₃ h₂

end IsCompatibleWithColimitsOfShape

end InfinityCat
