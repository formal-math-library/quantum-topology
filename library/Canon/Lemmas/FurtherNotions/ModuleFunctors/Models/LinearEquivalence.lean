import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.InfinityCat.CommutativeModules.LiftInner
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Models.Extension
import Canon.Lemmas.FurtherNotions.ModuleFunctors.Restriction
import Canon.Lemmas.FurtherNotions.ModuleFunctors.SectionTransformations

/-!
# Functors of modules are linear functors of their restrictions

Let `N` and `T` be modules over a symmetric monoidal infinity-category `q`.  Restricted along the
cut functor they are left tensored over the monoidal infinity-category underlying `q`, and
restriction is an equivalence from the infinity-category of colimit-preserving functors of modules
to that of colimit-preserving linear functors (compare Lurie, *Higher algebra*, Section 4.5.1).

## Main results

* `FurtherNotions.exists_isEquivalence_moduleFunctorsToLinear`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat MonoidalClosed Checks.RestrictedModuleFunctors

noncomputable section

namespace FurtherNotions

variable {V N T : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sT : T ⟶ NMarked.{u} Unit} {rT : T ⟶ V}

/-- The map of the restriction of a module to the simplex category. -/
theorem restrictionToMonoidal_comp (hN : IsCommutativeModule q sN rN) :
    commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq ≫ associativeMonoidal q =
      pullback.snd sN NMarked.cut :=
  pullback.lift_snd _ _ _

section Linear

variable (hN : IsCommutativeModule q sN rN) (hT : IsCommutativeModule q sT rT)

/-- The colimit-preserving linear functors between the restrictions of two modules. -/
abbrev linearRestrictions : ((ihom (commutativeModuleRestriction sN)).obj
    (commutativeModuleRestriction sT)).Subcomplex :=
  cocontinuousLinearFunctors.{w} (associativeMonoidal q)
    (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq)
    (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq)

/-- The family of the linear functors, with values in the module. -/
abbrev linearFamily :
    commutativeModuleRestriction sN ⊗ (linearRestrictions.{w} hN hT : SSet.{u}) ⟶ T :=
  uncurry (linearRestrictions.{w} hN hT).ι ≫ pullback.fst sT NMarked.cut

/-- The linear functors lie over the monoidal infinity-category. -/
theorem uncurry_linearRestrictions_comp :
    uncurry (linearRestrictions.{w} hN hT).ι ≫
        commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq =
      fst _ _ ≫ commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq :=
  uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left.trans inf_le_left))

/-- The linear functors lie over the simplex category. -/
@[reassoc]
theorem uncurry_linearRestrictions_snd :
    uncurry (linearRestrictions.{w} hN hT).ι ≫ pullback.snd sT NMarked.cut =
      fst _ _ ≫ pullback.snd sN NMarked.cut := by
  have h := congrArg (· ≫ pullback.snd _ _) (uncurry_linearRestrictions_comp.{w} hN hT)
  simpa only [commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_snd] using h

/-- The linear functors lie over the marked sets. -/
theorem linearFamily_base :
    linearFamily.{w} hN hT ≫ sT = fst _ _ ≫ pullback.fst sN NMarked.cut ≫ sN := by
  rw [Category.assoc, pullback.condition, uncurry_linearRestrictions_snd_assoc, pullback.condition]

/-- The linear functors lie over the algebra. -/
theorem linearFamily_algebra :
    linearFamily.{w} hN hT ≫ rT = fst _ _ ≫ pullback.fst sN NMarked.cut ≫ rN := by
  have h := congrArg (· ≫ pullback.fst _ _) (uncurry_linearRestrictions_comp.{w} hN hT)
  simpa only [commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_fst] using h

end Linear

/-- Maps to the restriction of a module that have the same intervals are equivalent over the
monoidal infinity-category when the maps to the module are equivalent over the algebra. -/
theorem areNaturallyEquivalentOver_restriction {Y : SSet.{u}} (hT : IsCommutativeModule q sT rT)
    {F G : Y ⟶ commutativeModuleRestriction sT}
    (h : F ≫ pullback.snd sT NMarked.cut = G ≫ pullback.snd sT NMarked.cut)
    (hFG : AreNaturallyEquivalentOver (pullback.lift rT sT hT.comp_eq)
      (F ≫ pullback.fst sT NMarked.cut) (G ≫ pullback.fst sT NMarked.cut)) :
    AreNaturallyEquivalentOver (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq) F G := by
  have := hT.isCoCartesianFibration.1
  have := hT.isLeftTensored.isIsofibration.2.2.1
  obtain ⟨θ, θ₀, θ₁, θp, hθ⟩ := hFG.exists_invertibleTransformation
  have hs : θ ≫ sT = (fst _ _ ≫ F ≫ pullback.snd sT NMarked.cut) ≫ NMarked.cut := by
    have e := congrArg (· ≫ pullback.snd _ _) θp
    simp only [Category.assoc, pullback.lift_snd] at e
    rw [e, pullback.condition, Category.assoc, Category.assoc]
  have hr : θ ≫ rT = fst _ _ ≫ F ≫ pullback.fst sT NMarked.cut ≫ rT := by
    have e := congrArg (· ≫ pullback.fst _ _) θp
    simpa only [Category.assoc, pullback.lift_fst] using e
  refine areNaturallyEquivalentOver_of_transformation (pullback.lift θ _ hs)
    (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_) (pullback.hom_ext ?_ ?_) fun y => ?_
  · rw [Category.assoc, pullback.lift_fst, θ₀]
  · rw [Category.assoc, pullback.lift_snd, ι₀_fst_assoc]
  · rw [Category.assoc, pullback.lift_fst, θ₁]
  · rw [Category.assoc, pullback.lift_snd, ι₁_fst_assoc, h]
  · simp only [commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_fst,
      pullback.lift_fst_assoc, hr]
  · simp only [commutativeModuleRestrictionToMonoidal, Category.assoc, pullback.lift_snd]
  · refine isInvertibleEdge_of_isPullback (IsPullback.of_hasPullback sT NMarked.cut) _
      (isInvertibleEdge_of_edge_eq ?_ (hθ y)) (s := (F ≫ pullback.snd sT NMarked.cut).app _ y) ?_
    · refine Eq.trans ?_ (SSet.yonedaEquiv_comp _ _)
      rw [Category.assoc, pullback.lift_fst]
      rfl
    · change (pullback.snd sT NMarked.cut).app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, pullback.lift_snd]
      exact component_fst_comp _ y

section Restriction

variable (hN : IsCommutativeModule q sN rN) (hT : IsCommutativeModule q sT rT)

/-- The values of the family of the linear functors preserve colimits and are linear. -/
theorem linearRestrictions_vertex (x : (linearRestrictions.{w} hN hT : SSet.{u}) _⦋0⦌) :
    ∃ h : IsLinearFunctor (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq)
        (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq)
        (lift (𝟙 _) (SSet.const x) ≫ uncurry (linearRestrictions.{w} hN hT).ι),
      SSet.PreservesSmallColimits.{w} h.underlying := by
  have h := (vertex_mem_fullSubcomplex_iff _).1 x.2.2
  have e : (homVertexEquiv _ _).symm x.1 = _ :=
    homVertexEquiv_symm_family (linearRestrictions.{w} hN hT).ι x
  exact e ▸ h

/-- A linear functor into the restriction of a module keeps coCartesian edges when its values are
read in the module. -/
theorem isCoCartesianEdge_linearFamily (x : (linearRestrictions.{w} hN hT : SSet.{u}) _⦋0⦌)
    (e : (commutativeModuleRestriction sN) _⦋1⦌)
    (he : IsCoCartesianEdge (pullback.snd sN NMarked.cut) e) :
    IsCoCartesianEdge sT ((lift (𝟙 _) (SSet.const x) ≫ linearFamily.{w} hN hT).app _ e) := by
  obtain ⟨⟨-, h⟩, -⟩ := linearRestrictions_vertex hN hT x
  rw [restrictionToMonoidal_comp hN, restrictionToMonoidal_comp hT] at h
  exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hT.isCoCartesianFibration
    (IsPullback.of_hasPullback sT NMarked.cut) _).2 (h e he)

/-- **Recognition.**  A map of modules whose restriction is equivalent to a colimit-preserving
linear functor is a colimit-preserving functor of modules. -/
theorem isCocontinuousModuleFunctor_of_restrict {F : N ⟶ T} (hs : F ≫ sT = sN) (hr : F ≫ rT = rN)
    {K : commutativeModuleRestriction sN ⟶ commutativeModuleRestriction sT}
    (hK : ∃ h : IsLinearFunctor (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq)
        (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq) K,
      SSet.PreservesSmallColimits.{w} h.underlying)
    (h : AreNaturallyEquivalentOver (commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq)
      (restrict hs) K) : IsCocontinuousModuleFunctor.{w} sN rN sT rT F := by
  obtain ⟨hl, hc⟩ := hK
  have hE := hT.isLeftTensored.isCoCartesianFibration
  have := hE.1
  have h' := h.comp_of_comm (𝟙 _) (associativeMonoidal q) (Category.id_comp _)
  rw [Category.comp_id, Category.comp_id] at h'
  have hm : restrict hs ≫ commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq =
      commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq :=
    (CatTransfer.comp_eq_of_areNaturallyEquivalentOver h).symm.trans hl.1
  refine (isCocontinuousModuleFunctor_iff hN hT hs hr).2
    ⟨⟨hm, fun e he => (h'.isCoCartesianEdge_app_iff hE e).2 (hl.2 e he)⟩, ?_⟩
  exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
    (h'.fibreMap _)).2 hc

/-- **Families of linear functors are equivalent** as soon as their maps to the module are
equivalent over the algebra. -/
theorem areNaturallyEquivalent_of_linearFamily {X : SSet.{u}}
    {F G : X ⟶ (linearRestrictions.{w} hN hT : SSet.{u})}
    (h : AreNaturallyEquivalentOver (pullback.lift rT sT hT.comp_eq)
      (_ ◁ F ≫ linearFamily.{w} hN hT) (_ ◁ G ≫ linearFamily.{w} hN hT)) :
    AreNaturallyEquivalent F G := by
  have := hT.isLeftTensored.isIsofibration.2.2.1
  have hs : ∀ F : X ⟶ (linearRestrictions.{w} hN hT : SSet.{u}),
      uncurry (F ≫ (linearRestrictions.{w} hN hT).ι) ≫ pullback.snd sT NMarked.cut =
        fst _ _ ≫ pullback.snd sN NMarked.cut := fun F => by
    rw [uncurry_natural_left, Category.assoc, uncurry_linearRestrictions_snd, whiskerLeft_fst_assoc]
  have h' := areNaturallyEquivalentOver_restriction hT ((hs F).trans (hs G).symm)
    (by simpa only [uncurry_natural_left, Category.assoc] using h)
  obtain ⟨H, h₀, h₁, hH, hinv⟩ := h'.exists_invertibleTransformation
  have hb : H ≫ commutativeModuleRestrictionToMonoidal q sT rT hT.comp_eq =
      fst _ _ ≫ fst _ _ ≫ commutativeModuleRestrictionToMonoidal q sN rN hN.comp_eq := by
    rw [hH, uncurry_natural_left, Category.assoc, uncurry_linearRestrictions_comp,
      whiskerLeft_fst_assoc]
  exact areNaturallyEquivalent_linearFunctorsOn (P := fun K => ∃ h : IsLinearFunctor _ _ _ K,
    SSet.PreservesSmallColimits.{w} h.underlying) hT.isLeftTensored
    hN.isLeftTensored.isCoCartesianFibration H h₀ h₁ hb fun m x => hinv _

/-- A family of functors of modules keeps coCartesian edges. -/
theorem isCoCartesianEdge_cocontinuousModuleFunctors
    (x : (cocontinuousModuleFunctors.{w} sN rN sT rT : SSet.{u}) _⦋0⦌) (e : N _⦋1⦌)
    (he : IsCoCartesianEdge sN e) : IsCoCartesianEdge sT ((lift (𝟙 N) (SSet.const x) ≫
      uncurry (cocontinuousModuleFunctors.{w} sN rN sT rT).ι).app _ e) := by
  rw [← homVertexEquiv_symm_app_eq_lift_comp_uncurry]
  exact ((vertex_mem_fullSubcomplex_iff _).1 x.2.2).2.2.1 e he

include hN in
/-- **Families of functors of modules are equivalent** as soon as they are so on the restriction. -/
theorem areNaturallyEquivalent_of_moduleFamily {X : SSet.{u}}
    {F : Fin 2 → (X ⟶ (cocontinuousModuleFunctors.{w} sN rN sT rT : SSet.{u}))}
    (h : AreNaturallyEquivalentOver (pullback.lift rT sT hT.comp_eq)
      (pullback.fst sN NMarked.cut ▷ X ≫ uncurry (F 0 ≫ Subcomplex.ι _))
      (pullback.fst sN NMarked.cut ▷ X ≫ uncurry (F 1 ≫ Subcomplex.ι _))) :
    AreNaturallyEquivalent (F 0) (F 1) := by
  have := hT.isIsofibration.1
  have := hT.innerFibration_lift
  have key := areNaturallyEquivalentOver_of_restriction hN hT
    (F := fun i => uncurry (F i ≫ (cocontinuousModuleFunctors.{w} sN rN sT rT).ι)) (fun i => ?_)
    (fun i x e he => ?_) h
  · refine areNaturallyEquivalent_of_uncurry (π := lift sT rT) (m := lift sN rN)
      (P := IsCocontinuousModuleFunctor.{w} sN rN sT rT) ?_
    have h' := key.comp_of_comm (q := lift sT rT) (𝟙 _) (lift (pullback.snd _ _) (pullback.fst _ _))
      (by rw [Category.id_comp, comp_lift, pullback.lift_fst, pullback.lift_snd])
    rwa [Category.comp_id, Category.comp_id] at h'
  · rw [uncurry_natural_left]
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, uncurry_cocontinuousModuleFunctors_algebra,
        whiskerLeft_fst_assoc]
    · simp only [Category.assoc, pullback.lift_snd, uncurry_cocontinuousModuleFunctors_base,
        whiskerLeft_fst_assoc]
  · have := isCoCartesianEdge_cocontinuousModuleFunctors ((F i).app _ x) e he
    rw [uncurry_natural_left, lift_whiskerLeft_assoc, const_comp]
    exact this

end Restriction

/-- **Functors of modules are linear functors of the restrictions**: restriction along the cut
functor is an equivalence from the colimit-preserving functors of modules to the colimit-preserving
linear functors of their restrictions. -/
theorem exists_isEquivalence_moduleFunctorsToLinear (hN : IsCommutativeModule q sN rN)
    (hT : IsCommutativeModule q sT rT) :
    ∃ R : (cocontinuousModuleFunctors.{w} sN rN sT rT : SSet.{u}) ⟶ linearRestrictions.{w} hN hT,
      uncurry (R ≫ (linearRestrictions.{w} hN hT).ι) =
        restrictFamily _ uncurry_cocontinuousModuleFunctors_base ∧
      IsEquivalence R := by
  obtain ⟨R, hR⟩ := exists_moduleFunctorsToLinear.{w} hN hT
  refine ⟨R, hR, ?_⟩
  obtain ⟨F, hF, hFc, hFG⟩ := exists_moduleExtension hN hT (linearFamily_base hN hT)
    (linearFamily_algebra hN hT) (isCoCartesianEdge_linearFamily.{w} hN hT)
  have hs : F ≫ sT = fst N _ ≫ sN := by
    simpa only [Category.assoc, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) hF
  have hr : F ≫ rT = fst N _ ≫ rN := by
    simpa only [Category.assoc, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) hF
  have hv : ∀ x : (linearRestrictions.{w} hN hT : SSet.{u}) _⦋0⦌,
      IsCocontinuousModuleFunctor.{w} sN rN sT rT (lift (𝟙 N) (SSet.const x) ≫ F) := fun x => by
    refine isCocontinuousModuleFunctor_of_restrict hN hT
      (by rw [Category.assoc, hs, lift_fst_assoc, Category.id_comp])
      (by rw [Category.assoc, hr, lift_fst_assoc, Category.id_comp])
      (linearRestrictions_vertex hN hT x) (areNaturallyEquivalentOver_restriction hT ?_ ?_)
    · rw [pullback.lift_snd, Category.assoc, uncurry_linearRestrictions_snd, lift_fst_assoc,
        Category.id_comp]
    · have h := CatTransfer.areNaturallyEquivalentOver_comp_left (lift (𝟙 _) (SSet.const x)) hFG
      rw [pullback.lift_fst]
      rwa [lift_whiskerRight_assoc, Category.id_comp] at h
  obtain ⟨S, hS⟩ : ∃ S : (linearRestrictions.{w} hN hT : SSet.{u}) ⟶
      cocontinuousModuleFunctors.{w} sN rN sT rT, uncurry (S ≫ Subcomplex.ι _) = F :=
    exists_hom_sectionsWith (π := lift sT rT) (m := lift sN rN) F
      (by rw [comp_lift, comp_lift, hs, hr]) hv
  rw [uncurry_natural_left] at hS
  have := hT.isIsofibration.1
  have := hT.innerFibration_lift
  have := hT.isLeftTensored.isIsofibration.2.2.1
  have hR' : _ ◁ R ≫ linearFamily.{w} hN hT = pullback.fst sN NMarked.cut ▷ _ ≫
      uncurry (cocontinuousModuleFunctors.{w} sN rN sT rT).ι := by
    rw [linearFamily, ← uncurry_natural_left_assoc, hR, pullback.lift_fst]
  have hRS : AreNaturallyEquivalent (R ≫ S) (𝟙 _) := by
    refine areNaturallyEquivalent_of_moduleFamily hN hT (F := ![R ≫ S, 𝟙 _]) ?_
    have h := CatTransfer.areNaturallyEquivalentOver_comp_left (_ ◁ R) hFG
    rw [hR', whisker_exchange_assoc, ← hS, ← whiskerLeft_comp_assoc, ← uncurry_natural_left] at h
    exact h
  have hSR : AreNaturallyEquivalent (S ≫ R) (𝟙 _) := by
    refine areNaturallyEquivalent_of_linearFamily hN hT ?_
    rw [whiskerLeft_comp_assoc, hR', whisker_exchange_assoc, hS, whiskerLeft_id, Category.id_comp]
    exact hFG
  have hq : Quasicategory (cocontinuousModuleFunctors.{w} sN rN sT rT : SSet.{u}) :=
    quasicategory_sectionsWith (π := lift sT rT) (m := lift sN rN) _
  exact ⟨hq, quasicategory_linearFunctorsOn fun K =>
    ∃ h : IsLinearFunctor _ _ _ K, SSet.PreservesSmallColimits.{w} h.underlying, S, hRS.symm, hSR⟩

end FurtherNotions
