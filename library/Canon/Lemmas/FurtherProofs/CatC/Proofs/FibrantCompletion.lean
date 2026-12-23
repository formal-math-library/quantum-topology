import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CompletionInvariance
import Canon.Bridge.Proofs.HigherCat.Morita.Fibrant
import Canon.HigherCat.SymmetricMonoidalSegal
import Canon.Lemmas.HigherFusion.GappedBoundary.Chains.ChainSegal

/-!
# Fibrant completions of symmetric monoidal Segal spaces

A functor from Segal's category to n-fold Segal spaces has a completion at every value whose
diagram is injectively fibrant. Dwyer–Kan equivalences of n-fold Segal spaces are seen as weak
equivalences by the mapping spaces into complete ones, so the completion is symmetric monoidal
when the Segal maps of the functor are Dwyer–Kan equivalences.

## Main results

* `FurtherProofs.CatC.isStablyLocal_of_isDwyerKanEquivalence`
* `FurtherProofs.CatC.exists_fibrantCompletion_levels`
* `FurtherProofs.CatC.isSymmetricMonoidalComplete_of_isCompletion`
* `FurtherProofs.CatC.exists_fibrantCompletion`
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (IsStablyLocal)
open CobordismGeneral.Models (isStablyLocal_of_comp_right isStablyLocal_of_isCompletion_of_kan)

namespace FurtherProofs.CatC

variable {n : ℕ}

/-- Dwyer–Kan equivalences of n-fold Segal spaces with Kan levels are stably local. -/
theorem isStablyLocal_of_isDwyerKanEquivalence {X Y : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y}
    (hf : IsDwyerKanEquivalence f) (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y)
    (kX : ∀ k, SSet.KanComplex (X.obj k)) (kY : ∀ k, SSet.KanComplex (Y.obj k)) :
    IsStablyLocal f := by
  obtain ⟨L, η, hL⟩ := Canon.MultiSimplicialSpace.exists_completion_functor.{u} n
  have h := Canon.MultiSimplicialSpace.isCompletion_of_completionCells
    (canon_isNFoldSegalSpace hY kY) (hL Y).1 (hL Y).2
  have hc := isCompleteNFoldSegal_of_canon h.isComplete
  exact isStablyLocal_of_comp_right h.isStablyLocal (isStablyLocal_of_isCompletion_of_kan
    ⟨hX, hc, hf.comp_of_isNFoldSegal (isDwyerKanEquivalence_of_universal h) hc.1⟩ kX
    h.isComplete.isKan)

/-- Functors to n-fold Segal spaces have fibrant completions, value by value. -/
theorem exists_fibrantCompletion_levels {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : ∀ m, IsNFoldSegal (A.obj m)) (kA : ∀ m k, SSet.KanComplex ((A.obj m).obj k)) :
    ∃ (K : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (i : A ⟶ K),
      Canon.IsInjectivelyFibrant (toGammaSpace K) ∧ ∀ m, IsCompletion (i.app m) := by
  obtain ⟨F, θ, h⟩ := Canon.GammaSpace.exists_completeReplacement.{u} n
  obtain ⟨hF, hF', hθ⟩ := h (toGammaSpace A)
  let e := toGammaSpaceOfGammaSpace (F.obj (toGammaSpace A))
  obtain ⟨i, hi⟩ := exists_toGammaSpaceMap_eq (B := ofGammaSpace (F.obj (toGammaSpace A)))
    (θ.app (toGammaSpace A) ≫ e.inv)
  refine ⟨_, i, isInjectivelyFibrant_of_iso e.symm hF, fun m => ?_⟩
  let t : (toGammaSpace A).level m ⟶ (F.obj (toGammaSpace A)).level m :=
    (Functor.curry.map (θ.app (toGammaSpace A))).app (Canon.SegalGamma.mk m)
  have key : i.app m = (toGammaSpaceLevel A m).inv ≫ t := by
    refine NatTrans.ext (funext fun k => ?_)
    have := NatTrans.congr_app hi (Canon.SegalGamma.mk m, k)
    exact this.trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  have hc : Canon.MultiSimplicialSpace.IsCompletion (i.app m) :=
    { isNFold := canon_isNFoldSegalSpace (hA m) (kA m)
      isComplete := hF' m
      universal := fun Z hZ hZ' => by
        have e := Canon.mapSpace.precomp_comp (toGammaSpaceLevel A m).inv t Z
        rw [key]
        exact e ▸ (hθ m Z hZ hZ').comp (Canon.mapSpace.isWeakEquivalence_precomp_of_levelwise
          (fun k => .of_isIso ((toGammaSpaceLevel A m).inv.app k)) hZ') }
  exact ⟨hA m, isCompleteNFoldSegal_of_canon (hF' m), isDwyerKanEquivalence_of_universal hc⟩

/-- Completions of the values of a symmetric monoidal Segal space form a complete one. -/
theorem isSymmetricMonoidalComplete_of_isCompletion
    {A K : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hA : IsSymmetricMonoidalSegal A)
    (kA : ∀ m k, SSet.KanComplex ((A.obj m).obj k)) (i : A ⟶ K)
    (hi : ∀ m, IsCompletion (i.app m)) : IsSymmetricMonoidalComplete K := by
  refine ⟨⟨fun m => (hi m).2.1.1, fun m k => ?_⟩, fun m => (hi m).2.1⟩
  have hc : ∀ m, Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (K.obj m) := fun m =>
    canon_isCompleteNFoldSegalSpace (hi m).2.1
  have hl : ∀ m, IsStablyLocal (i.app m) := fun m =>
    isStablyLocal_of_isCompletion_of_kan (hi m) (kA m) (hc m).isKan
  let s : ∀ C : SegalGamma ⥤ NUpleSimplicialSpace.{u} n,
      C.obj m ⟶ ∏ᶜ fun _ : Fin m => C.obj (1 : ℕ) := fun C =>
    Pi.lift fun β => C.map (SegalGamma.segalMorphism m β)
  have hs : IsStablyLocal (s A) := isStablyLocal_of_isDwyerKanEquivalence (hA.2 m) (hA.1 m)
    (HigherFusion.isNFoldSegal_power _ (hA.1 (1 : ℕ)) m) (kA m) fun k => by
      have := kA (1 : ℕ) k
      have := kanComplex_pi fun _ : Fin m => (A.obj (1 : ℕ)).obj k
      exact Canon.kanComplex_of_iso (piObjIso (fun _ : Fin m => A.obj (1 : ℕ)) k).symm
  have sq : i.app m ≫ s K = s A ≫ Limits.Pi.map fun _ : Fin m => i.app (1 : ℕ) := by
    refine Pi.hom_ext _ _ fun β => ?_
    simp [s]
  have hw := Canon.MultiSimplicialSpace.isLevelwiseWeakEquivalence_pi_of_local (hc m)
    (fun _ => hc (1 : ℕ)) (s K) (fun Z hZ hZ' => by
      refine (Canon.IsWeakEquivalence.comp_iff_left
        ((hl m).isWeakEquivalence_precomp hZ hZ')).1 ?_
      rw [← Canon.mapSpace.precomp_comp, sq]
      exact (hs.comp ((hl (1 : ℕ)).piMap m)).isWeakEquivalence_precomp hZ hZ') k
  have e : (Pi.lift fun β : Fin m => (K.map (SegalGamma.segalMorphism m β)).app k) =
      (s K).app k ≫ (piObjIso (fun _ : Fin m => K.obj (1 : ℕ)) k).hom := by
    refine Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, piObjIso_hom_comp_π, ← NatTrans.comp_app]
    simp [s]
  rw [e]
  exact ((isWeakEquivalence_iff _).1 hw).comp (isWeakEquivalence_of_isIso _)

/-- Symmetric monoidal Segal spaces have fibrant completions. -/
theorem exists_fibrantCompletion {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (hA : IsSymmetricMonoidalSegal A) (kA : ∀ m k, SSet.KanComplex ((A.obj m).obj k)) :
    ∃ (K : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (i : A ⟶ K), IsSymmetricMonoidalComplete K ∧
      Canon.IsInjectivelyFibrant (Bridge.toGammaSpace K) ∧ ∀ m, IsCompletion (i.app m) := by
  obtain ⟨K, i, hK, hi⟩ := exists_fibrantCompletion_levels hA.1 kA
  exact ⟨K, i, isSymmetricMonoidalComplete_of_isCompletion hA kA i hi, hK, hi⟩

end FurtherProofs.CatC
