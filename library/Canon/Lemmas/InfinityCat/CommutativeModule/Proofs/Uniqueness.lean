import Canon.Lemmas.InfinityCat.CommutativeModule.Proofs.Existence
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus

/-!
# Left actions are modules

Let `q` be a symmetric monoidal infinity-category.  Restriction along the cut functor gives an
equivalence, up to equivalence, between modules over `q` and infinity-categories that are left
tensored over the monoidal infinity-category underlying `q`: every one of these is the restriction
of a module, and maps of modules are maps of their restrictions (compare Lurie, *Higher algebra*,
Corollary 4.5.1.5).

## Main results

* `InfinityCat.exists_moduleMap` and `InfinityCat.areNaturallyEquivalentOver_moduleMap`: maps of
  modules are maps of restrictions.
* `InfinityCat.exists_isEquivalence_of_restriction`: a module is determined by its restriction.
* `InfinityCat.existsUnique_isCommutativeModule`: left actions are modules.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FurtherNotions

namespace InfinityCat

variable {V N T : SSet.{u}} {q : V ⟶ NFin.{u}} {s : N ⟶ NMarked.{u} Unit} {t : N ⟶ V}
  {s' : T ⟶ NMarked.{u} Unit} {t' : T ⟶ V}

/-- **Maps of modules from maps of their restrictions.** -/
theorem exists_moduleMap (h : IsCommutativeModule q s t) (h' : IsCommutativeModule q s' t')
    {G : commutativeModuleRestriction s ⟶ T} (hGs : G ≫ s' = pullback.fst _ _ ≫ s)
    (hGt : G ≫ t' = pullback.fst _ _ ≫ t)
    (hGc : ∀ e, IsCoCartesianEdge (pullback.snd s NMarked.cut) e →
      IsCoCartesianEdge s' (G.app _ e)) :
    ∃ F : N ⟶ T, F ≫ pullback.lift t' s' h'.comp_eq = pullback.lift t s h.comp_eq ∧
      (∀ e : N _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge s' (F.app _ e)) ∧
      AreNaturallyEquivalentOver (pullback.lift t' s' h'.comp_eq) (pullback.fst _ _ ≫ F) G := by
  let x : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  obtain ⟨F, hF, hFc, hFG⟩ := exists_moduleExtension (X := Δ[0]) h h'
    (G := fst _ _ ≫ G) (by rw [Category.assoc, hGs]) (by rw [Category.assoc, hGt])
    (fun y e he => by
      rw [lift_fst_assoc, Category.id_comp]
      exact hGc e he)
  refine ⟨lift (𝟙 N) (SSet.const x) ≫ F, ?_, hFc x, ?_⟩
  · rw [Category.assoc, hF, lift_fst_assoc, Category.id_comp]
  · have := CatTransfer.areNaturallyEquivalentOver_comp_left
      (lift (𝟙 (commutativeModuleRestriction s)) (SSet.const x)) hFG
    rwa [lift_fst_assoc, Category.id_comp, lift_whiskerRight_assoc, Category.id_comp,
      ← Category.comp_id (pullback.fst s NMarked.cut), ← comp_const (pullback.fst s NMarked.cut) x,
      ← comp_lift, Category.assoc] at this

/-- **Maps of modules are determined by their restrictions.** -/
theorem areNaturallyEquivalentOver_moduleMap (h : IsCommutativeModule q s t)
    (h' : IsCommutativeModule q s' t') {F F' : N ⟶ T}
    (hF : F ≫ pullback.lift t' s' h'.comp_eq = pullback.lift t s h.comp_eq)
    (hF' : F' ≫ pullback.lift t' s' h'.comp_eq = pullback.lift t s h.comp_eq)
    (hFc : ∀ e : N _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge s' (F.app _ e))
    (hF'c : ∀ e : N _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge s' (F'.app _ e))
    (hFF' : AreNaturallyEquivalentOver (pullback.lift t' s' h'.comp_eq)
      (pullback.fst s NMarked.cut ≫ F) (pullback.fst s NMarked.cut ≫ F')) :
    AreNaturallyEquivalentOver (pullback.lift t' s' h'.comp_eq) F F' := by
  let x : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hx : ∀ (y : (Δ[0] : SSet.{u}) _⦋0⦌) (K : N ⟶ T),
      lift (𝟙 N) (SSet.const y) ≫ fst N Δ[0] ≫ K = K := fun y K => by
    rw [lift_fst_assoc, Category.id_comp]
  have key := areNaturallyEquivalentOver_of_restriction (X := Δ[0]) h h'
    (F := ![fst _ _ ≫ F, fst _ _ ≫ F'])
    (Fin.forall_fin_two.2 ⟨(Category.assoc _ _ _).trans (congrArg _ hF),
      (Category.assoc _ _ _).trans (congrArg _ hF')⟩)
    (Fin.forall_fin_two.2 ⟨fun y e he => (congrArg (fun K : N ⟶ T => IsCoCartesianEdge s'
        (K.app _ e)) (hx y F)).mpr (hFc e he),
      fun y e he => (congrArg (fun K : N ⟶ T => IsCoCartesianEdge s'
        (K.app _ e)) (hx y F')).mpr (hF'c e he)⟩)
    (by
      have := CatTransfer.areNaturallyEquivalentOver_comp_left (fst _ Δ[0]) hFF'
      rwa [← whiskerRight_fst_assoc, ← whiskerRight_fst_assoc] at this)
  have := CatTransfer.areNaturallyEquivalentOver_comp_left (lift (𝟙 N) (SSet.const x)) key
  exact (congrArg₂ (AreNaturallyEquivalentOver _) (hx x F) (hx x F')).mp this

/-- The number of points of a marked set is the length of an interval. -/
theorem exists_cut_eq (x : (NMarked.{u} Unit) _⦋0⦌) :
    ∃ y : (NDelta.{u} 1) _⦋0⦌, NMarked.cut.app _ y = x :=
  ⟨NDelta.pt fun _ => ⦋(x.obj 0).card⦌, ComposableArrows.ext₀ (congrArg ULift.up (by
    change DeltaN.numCells (fun _ : Fin 1 => ⦋(x.obj 0).card⦌) = (x.obj 0).card
    simp [DeltaN.numCells]))⟩

/-- **A map of modules is an equivalence if its restriction is.** -/
theorem isEquivalence_of_restriction (h : IsCommutativeModule q s t)
    (h' : IsCommutativeModule q s' t') {F : N ⟶ T} (hF : F ≫ s' = s)
    (hFc : ∀ e : N _⦋1⦌, IsCoCartesianEdge s e → IsCoCartesianEdge s' (F.app _ e))
    {E : commutativeModuleRestriction s ⟶ commutativeModuleRestriction s'} (hE : IsEquivalence E)
    (hEs : E ≫ pullback.snd _ _ = pullback.snd _ _)
    (hFE : AreNaturallyEquivalentOver s' (pullback.fst _ _ ≫ F) (E ≫ pullback.fst _ _)) :
    IsEquivalence F := by
  subst hF
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hs := h.isCoCartesianFibration
  have hs' := h'.isCoCartesianFibration
  have := hs.1
  have := hs'.1
  have sq := IsPullback.of_hasPullback (F ≫ s') NMarked.cut.{u}
  have sq' := IsPullback.of_hasPullback s' NMarked.cut.{u}
  have := (hs.of_isPullback sq).1
  have := (hs'.of_isPullback sq').1
  refine isEquivalence_of_fibrewise hs' hs hFc fun x => ?_
  obtain ⟨y, rfl⟩ := exists_cut_eq x
  refine (ModuleExistence.isEquivalence_fibreMapOver_fst sq y).of_comp_left
    (IsEquivalence.of_areNaturallyEquivalent ?_ (AreNaturallyEquivalentOver.fibreMapOver
      (hF := by rw [Category.assoc, pullback.condition, reassoc_of% hEs])
      (hG := by rw [Category.assoc, pullback.condition])
      (CatTransfer.areNaturallyEquivalentOver_symm hs' hFE) y))
  have hE' := hE.isEquivalenceOver (hs.of_isPullback sq) (hs'.of_isPullback sq') hEs
  exact (hE'.isEquivalence_fibreMap y).comp (ModuleExistence.isEquivalence_fibreMapOver_fst sq' y)

/-- **A module is determined by its restriction.**  An equivalence of the restrictions of two
modules along the cut functor, over the monoidal infinity-category underlying `q`, comes from an
equivalence of the modules, and this is unique up to equivalence. -/
theorem exists_isEquivalence_of_restriction (h : IsCommutativeModule q s t)
    (h' : IsCommutativeModule q s' t')
    {E : commutativeModuleRestriction s ⟶ commutativeModuleRestriction s'} (hE : IsEquivalence E)
    (hEr : E ≫ commutativeModuleRestrictionToMonoidal q s' t' h'.comp_eq =
      commutativeModuleRestrictionToMonoidal q s t h.comp_eq) :
    ∃ F : N ⟶ T, (IsEquivalence F ∧ F ≫ s' = s ∧ F ≫ t' = t ∧
      AreNaturallyEquivalentOver (pullback.lift t' s' h'.comp_eq) (pullback.fst _ _ ≫ F)
        (E ≫ pullback.fst _ _)) ∧
      ∀ F' : N ⟶ T, (IsEquivalence F' ∧ F' ≫ s' = s ∧ F' ≫ t' = t ∧
        AreNaturallyEquivalentOver (pullback.lift t' s' h'.comp_eq) (pullback.fst _ _ ≫ F')
          (E ≫ pullback.fst _ _)) →
        AreNaturallyEquivalentOver (pullback.lift t' s' h'.comp_eq) F F' := by
  have : Quasicategory (NDelta.{u} 1) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hs := h.isCoCartesianFibration
  have hs' := h'.isCoCartesianFibration
  have := hs'.1
  have := h'.isIsofibration.1
  have sq := IsPullback.of_hasPullback s NMarked.cut.{u}
  have sq' := IsPullback.of_hasPullback s' NMarked.cut.{u}
  have hEs : E ≫ pullback.snd _ _ = pullback.snd _ _ := by
    simpa only [commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_snd] using
      congrArg (· ≫ pullback.snd _ _) hEr
  have hEt : E ≫ pullback.fst _ _ ≫ t' = pullback.fst _ _ ≫ t := by
    simpa only [commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_fst] using
      congrArg (· ≫ pullback.fst _ _) hEr
  have hEc := (CatTransfer.exists_inverse_preserving (hs.of_isPullback sq) (hs'.of_isPullback sq')
    (hE.isEquivalenceOver (hs.of_isPullback sq) (hs'.of_isPullback sq') hEs)).2.1
  obtain ⟨F, hF, hFc, hFE⟩ := exists_moduleMap h h' (G := E ≫ pullback.fst _ _)
    (by rw [Category.assoc, pullback.condition, reassoc_of% hEs, pullback.condition])
    (by rw [Category.assoc, hEt])
    (fun e he => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hs' sq' _).2 (hEc e he))
  have hFs : F ≫ s' = s := by
    simpa only [Category.assoc, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) hF
  have hFt : F ≫ t' = t := by
    simpa only [Category.assoc, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) hF
  have hFE' := hFE.comp_of_comm (q := s') (𝟙 T) (pullback.snd _ _)
    ((Category.id_comp _).trans (pullback.lift_snd _ _ _).symm)
  rw [Category.comp_id, Category.comp_id] at hFE'
  refine ⟨F, ⟨isEquivalence_of_restriction h h' hFs hFc hE hEs hFE', hFs, hFt, hFE⟩,
    fun F' ⟨hF'e, hF's, hF't, hF'E⟩ => areNaturallyEquivalentOver_moduleMap h h' hF
      (pullback.hom_ext ?_ ?_) hFc
      (CatTransfer.exists_inverse_preserving hs hs' (hF'e.isEquivalenceOver hs hs' hF's)).2.1
      (LanglandsSpectral.areNaturallyEquivalentOver_trans hFE
        (LanglandsSpectral.areNaturallyEquivalentOver_symm hF'E))⟩
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, hF't]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, hF's]

/-- **Left actions are modules.**  Over a symmetric monoidal infinity-category `q` every
infinity-category that is left tensored over the monoidal infinity-category underlying `q` is the
restriction along the cut functor of a module over `q`, and this module is unique up to
equivalence. -/
theorem existsUnique_isCommutativeModule {M : SSet.{u}} {r : M ⟶ associativeMonoidalTotal q}
    (hq : IsSymmetricMonoidal q) (hr : IsLeftTensored (associativeMonoidal q) r) :
    ∃ (N : SSet.{u}) (s : N ⟶ NMarked.{u} Unit) (t : N ⟶ V) (h : IsCommutativeModule q s t)
      (φ : M ⟶ commutativeModuleRestriction s),
      (IsEquivalence φ ∧ φ ≫ commutativeModuleRestrictionToMonoidal q s t h.comp_eq = r) ∧
      ∀ (N' : SSet.{u}) (s' : N' ⟶ NMarked.{u} Unit) (t' : N' ⟶ V)
        (h' : IsCommutativeModule q s' t') (φ' : M ⟶ commutativeModuleRestriction s'),
        IsEquivalence φ' ∧ φ' ≫ commutativeModuleRestrictionToMonoidal q s' t' h'.comp_eq = r →
        ∃ F : N ⟶ N', IsEquivalence F ∧ F ≫ s' = s ∧ F ≫ t' = t ∧
          AreNaturallyEquivalentOver (pullback.lift t' s' h'.comp_eq) (φ ≫ pullback.fst _ _ ≫ F)
            (φ' ≫ pullback.fst _ _) := by
  obtain ⟨N, s, t, h, φ, hφ, hφr⟩ := exists_isCommutativeModule hq hr
  refine ⟨N, s, t, h, φ, ⟨hφ, hφr⟩, fun N' s' t' h' φ' ⟨hφ', hφ'r⟩ => ?_⟩
  have hτ := h.isLeftTensored.isIsofibration
  have := hτ.1
  have := hτ.2.2.1
  have := h'.isIsofibration.1
  have := h'.isIsofibration.2.2.1
  obtain ⟨ψ, H, K, hψ, ⟨hH₀, hH₁, hH, hHi⟩, hK₀, hK₁, hK, hKi⟩ :=
    hφ.exists_inverse_over_isofibration hr.isIsofibration hφr
  have hψe : IsEquivalence ψ := hφ.of_comp_right
    ((isEquivalence_of_isIso (𝟙 _)).of_areNaturallyEquivalent
      (AreNaturallyEquivalent.symm ⟨K, hK₀, hK₁, hKi⟩))
  obtain ⟨F, ⟨hF, hFs, hFt, hFE⟩, -⟩ := exists_isEquivalence_of_restriction h h'
    (E := ψ ≫ φ') (hψe.comp hφ') (by rw [Category.assoc, hφ'r, hψ])
  refine ⟨F, hF, hFs, hFt, ?_⟩
  refine LanglandsSpectral.areNaturallyEquivalentOver_trans
    (CatTransfer.areNaturallyEquivalentOver_comp_left φ hFE) ?_
  have := hr.isIsofibration.2.2.1
  have h₁ : AreNaturallyEquivalentOver r (φ ≫ ψ) (𝟙 M) :=
    areNaturallyEquivalentOver_of_transformation H hH₀ hH₁
      (by rw [hH, Category.assoc, hψ, hφr]) hHi
  have h₂ := h₁.comp_of_comm (q := pullback.lift t' s' h'.comp_eq) (φ' ≫ pullback.fst _ _)
    (restrictionBase q) (by
      rw [Category.assoc, (isPullback_restriction q s' t' h'.comp_eq).w, reassoc_of% hφ'r])
  simpa only [Category.assoc, Category.id_comp] using h₂

end InfinityCat
