import Canon.HigherFusion.Condensation.Envelope.Proofs
import Canon.Lemmas.HigherFusion.Condensation.Proofs.FullyFaithfulFunctors
import Canon.Lemmas.HigherFusion.Condensation.Proofs.TensorMonad

/-!
# The condensation monad on the composite of two bimodules is unique

A locally condensation complete category has a condensation complete extension, fully faithful on
arrows, and there a string of bimodules is one of condensations. So the condensation monad on the
composite of the arrows of two bimodules is determined.

## Main results

* `HigherFusion.Condensation.exists_chain`: strings of bimodules in a condensation complete category
  extend to chains.
* `HigherFusion.Condensation.isTensorMonad_unique`: uniqueness of the monad.
-/

universe u

open CategoryTheory Simplicial Opposite
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.Condensation

variable {n : ℕ}

/-- In a condensation complete category a string of bimodules extends to a chain of condensations
and of arrows between the condensates. -/
theorem exists_chain {K : NUpleSimplicialSpace.{u} (n + 1)} (hK : IsCompleteNFoldSegal K)
    (fK : Canon.IsInjectivelyFibrant K) (cK : IsCondensationComplete K)
    {k : Fin (n + 1) → SimplexCategory} (F : (walkingBimoduleStrings.{u} n).obj k ⟶ K) :
    ∃ G : (walkingChains.{u} n).obj k ⟶ K, (walkingBimoduleStringsι n).app k ≫ G = F := by
  have hT := (isFreeOn_walkingChainsUnit.{u} k).1
  obtain ⟨c, hc⟩ := (restrictionEquivalence n _ _ K ((walkingBimoduleStringsι n).app k)
    (isCompleteNFoldSegal_fullSub hT _) hT hK cK (isFullyFaithful_fullSubι _ _)
    (condensatesExhaust_stringsι k)).bijective_mapπ₀.2 (SSet.π₀.mk (coherentNat.ofNatTrans F))
  obtain ⟨G, rfl⟩ := exists_ofNatTrans_eq fK c
  rw [SSet.mapπ₀_mk, coherentNat.precomp_ofNatTrans] at hc
  have : Mono ((walkingBimoduleStringsι.{u} n).app k) := mono_fullSubι _ _
  have := Canon.mapSpace.fibration_precomp ((walkingBimoduleStringsι.{u} n).app k) fK
  have : SSet.KanComplex (Canon.mapSpace ((walkingBimoduleStrings.{u} n).obj k) K) :=
    Canon.mapSpace.kanComplex fK
  have h : SSet.π₀.mk ((Canon.mapSpace.precomp ((walkingBimoduleStringsι.{u} n).app k) K).app
      (op ⦋0⦌) (Canon.mapSpace.ofHom G)) = SSet.π₀.mk (Canon.mapSpace.ofHom F) := by
    refine (isWeakEquivalence_ofMapSpace _ fK).bijective_mapπ₀.1 ?_
    rw [Canon.mapSpace.precomp_ofHom, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ofMapSpace_ofHom,
      ofMapSpace_ofHom, hc]
  obtain ⟨G', hG, -⟩ := FusionFieldTheory.exists_π₀_mk_eq_of_fibration
    (Canon.mapSpace.precomp ((walkingBimoduleStringsι.{u} n).app k) K) (Canon.mapSpace.ofHom G) h
  obtain ⟨G', rfl⟩ := Canon.mapSpace.ofHom_surjective G'
  exact ⟨G', Canon.mapSpace.ofHom_injective ((Canon.mapSpace.precomp_ofHom _ _).symm.trans hG)⟩

/-- The condensation monad of two composable bimodules is unique. -/
theorem isTensorMonad_unique {C : NUpleSimplicialSpace.{u} (n + 1)} (hC : IsCompleteNFoldSegal C)
    (lC : IsLocallyCondensationComplete C)
    (F : (walkingBimoduleStrings.{u} n).obj (firstIndex n ⦋2⦌) ⟶ C)
    {b₁ b₂ : walkingBimodules.{u} n ⟶ C}
    (hb₁ : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (2 : Fin 3))) ≫ F = b₁)
    (hb₂ : (walkingBimoduleStrings.{u} n).map (firstHom n (SimplexCategory.δ (0 : Fin 3))) ≫ F = b₂)
    {x₀ x₂ : C.Obj} (h₀ : objMap b₁ (stringsObj (firstIndex n ⦋1⦌) ⟨0⟩) = x₀)
    (h₂ : objMap b₂ (stringsObj (firstIndex n ⦋1⦌) ⟨1⟩) = x₂)
    {ε ε' : SSet.π₀ (coherentNat (walkingCondensationMonad.{u} n) (C.homSpace x₀ x₂))}
    (hε : IsTensorMonad b₁ b₂ h₀ h₂ ε) (hε' : IsTensorMonad b₁ b₂ h₀ h₂ ε') : ε = ε' := by
  obtain ⟨K, f, hf, -, cK⟩ := exists_extension ⟨C, hC⟩ lC
  have hw := fun k : (Fin (n + 1) → SimplexCategory)ᵒᵖ => toFibrant_mem K k.unop
  have cD := (isCondensationComplete_iff_of_levelwise (toFibrant K).hom K.property
    (fibrantObj K).property hw).1 cK
  have hj : IsFullyFaithful (f.hom ≫ (toFibrant K).hom) :=
    (isFullyFaithful_comp_iff f.hom (toFibrant K).hom hC.1 K.property.1 (fibrantObj K).property.1
      hw).1 hf
  obtain ⟨G, hG⟩ := exists_chain (fibrantObj K).property
    (Canon.InjectiveReplacement.isInjectivelyFibrant (kanComplex_space_obj K)) cD
    (F ≫ f.hom ≫ (toFibrant K).hom)
  have e₁ : chainBimodule G (SimplexCategory.δ (2 : Fin 3)) = b₁ ≫ f.hom ≫ (toFibrant K).hom := by
    rw [chainBimodule, hG, ← hb₁]
    rfl
  have e₂ : chainBimodule G (SimplexCategory.δ (0 : Fin 3)) = b₂ ≫ f.hom ≫ (toFibrant K).hom := by
    rw [chainBimodule, hG, ← hb₂]
    rfl
  refine (hj.bijective_mapπ₀_postcomp hC (fibrantObj K).property _ x₀ x₂).1 ?_
  exact (hε _ (fibrantObj K).property cD.1 _ G e₁ e₂).trans
    (hε' _ (fibrantObj K).property cD.1 _ G e₁ e₂).symm

end HigherFusion.Condensation
