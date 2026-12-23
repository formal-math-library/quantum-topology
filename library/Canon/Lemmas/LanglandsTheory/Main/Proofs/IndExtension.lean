import Canon.Bridge.Proofs.DerivedGeometry.SupportConditions.QuasiSmoothClauses
import Canon.Lemmas.LanglandsTheory.Main.Proofs.ExtensionUnique

/-!
# Ind-completions of coherent sheaves with prescribed support

On an Artin stack with affine diagonal the coherent sheaves with support in any condition are
essentially small, so they have an Ind-completion with a colimit-preserving functor to
quasi-coherent sheaves that extends the inclusion, and any two such are equivalent over
quasi-coherent sheaves.  Neither quasi-smoothness nor the condition being closed or conical is
needed for this.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 4.4.

## Main results

* `LanglandsTheory.exists_indCompletion_supportedCoherent`
* `LanglandsTheory.exists_isEquivalence_over_qcoh`
-/

noncomputable section

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- The coherent sheaves with support in `N` have a small set of representatives among sheaves with
small fillers. -/
theorem exists_small_representatives (hY : IsArtinStack Y) (N : SupportCondition Y) :
    HasSmallFillers.{u} (QCoh Y : SSet.{u + 1}) ∧
      ∃ (ι : Type u) (g : ι → (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌),
        ∀ s : (supportedCoherent Y N : SSet.{u + 1}) _⦋0⦌,
          ∃ a, Nonempty (hoObj (g a).1 ≅ hoObj s.1) := by
  obtain ⟨-, -, ι, _, v, hv⟩ := hY
  obtain ⟨hf, hg⟩ := smallness_of_isSmoothAtlas (isEquivalence_toAnimated k)
    (fun R S φ hφ W hW hR => (((modules_satisfy_flatDescent_proved k).2 R S φ hφ).2 W hW hR).2.2.2.1)
    Y v hv
  exact ⟨hf, hg N⟩

/-- An Ind-completion with a colimit-preserving extension of the inclusion exists. -/
theorem exists_indCompletion_supportedCoherent (hY : IsArtinStack Y)
    (hl : IsLocallyAlmostOfFiniteType Y) (N : SupportCondition Y) :
    ∃ (I : SSet.{u + 1}) (j : (supportedCoherent Y N : SSet.{u + 1}) ⟶ I)
      (Ψ : I ⟶ (QCoh Y : SSet.{u + 1})), IsIndCompletion.{u} j ∧
        SSet.PreservesSmallColimits.{u} Ψ ∧
          AreEquivalentFunctors (j ≫ Ψ) (supportedCoherent Y N).ι := by
  obtain ⟨hf, ι, g, hg⟩ := exists_small_representatives hY N
  have := quasicategory_dgAlgebra k
  have hft := finiteType_zeroHomology_smoothPoints hl
  obtain ⟨hS, hc, hdet⟩ := qcoh_stable_cocomplete (isCoCartesianFibration_moduleFamilyProj k)
    exists_isPresentable_moduleCategory (fun R => isStableCategory_moduleCategory R)
    exists_adjunction_baseChange Y
  obtain ⟨hs, hr, -⟩ := isStableCategory_isExact_supportedCoherent (N := N) hS hdet
    fun y => have := hft y; Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨I, j, hj⟩ := exists_isIndCompletion_supportedCoherent g hg hf
  obtain ⟨Ψ, hΨ, h⟩ := exists_extension_supportedCoherent g hg hf hs hr hc hj
  exact ⟨I, j, Ψ, hj, hΨ, h⟩

/-- Two Ind-completions with colimit-preserving extensions of the inclusion are equivalent over
quasi-coherent sheaves. -/
theorem exists_isEquivalence_over_qcoh (hY : IsArtinStack Y) (N : SupportCondition Y)
    {I I' : SSet.{u + 1}} {j : (supportedCoherent Y N : SSet.{u + 1}) ⟶ I}
    {j' : (supportedCoherent Y N : SSet.{u + 1}) ⟶ I'} (hj : IsIndCompletion.{u} j)
    (hj' : IsIndCompletion.{u} j') {Ψ : I ⟶ (QCoh Y : SSet.{u + 1})}
    {Ψ' : I' ⟶ (QCoh Y : SSet.{u + 1})} (hΨ : SSet.PreservesSmallColimits.{u} Ψ)
    (hΨ' : SSet.PreservesSmallColimits.{u} Ψ')
    (h : AreEquivalentFunctors (j ≫ Ψ) (supportedCoherent Y N).ι)
    (h' : AreEquivalentFunctors (j' ≫ Ψ') (supportedCoherent Y N).ι) :
    ∃ U : I ⟶ I', InfinityCat.IsEquivalence U ∧ AreNaturallyEquivalent Ψ (U ≫ Ψ') := by
  obtain ⟨hf, ι, g, hg⟩ := exists_small_representatives hY N
  obtain ⟨J, _, φ, hφ⟩ := exists_small_model_supportedCoherent g hg hf
  have := quasicategory_qcoh Y
  have : Quasicategory (supportedCoherent Y N : SSet.{u + 1}) := hj.fst
  have hc : SSet.IsCocomplete.{u} (QCoh Y : SSet.{u + 1}) := isCocomplete_qcoh Y
  exact exists_isEquivalence_comp_extension hφ hj hj' (fun K hK _ p => hc K hK p)
    (fun K hK p c _ hc' => hΨ K hK p c hc') (fun K hK p c _ hc' => hΨ' K hK p c hc')
    ((CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv h).trans
      (CobordismGeneral.Localisation.areNaturallyEquivalent_of_natEquiv h').symm)

end LanglandsTheory

end
