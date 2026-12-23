import Canon.Lemmas.InfinityCat.BilinearRestriction
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.CommutativeModules.LiftInner
import Canon.Lemmas.InfinityCat.CommutativeModules.UnderlyingColimits
import Canon.Lemmas.InfinityCat.ModuleUnit.Retraction
import Canon.Lemmas.InfinityCat.ModuleUnit.UnitActionIdentity
import Canon.Lemmas.FurtherNotions.ModuleUnit.SectionEquivalences
import Canon.Lemmas.FurtherNotions.ModuleUnit.UnitSectionFibre

/-!
# A module is the tensor product of the algebra and itself

Restriction along the action identifies the colimit-preserving linear functors out of a module in
presentable infinity-categories with the bilinear functors out of the algebra and the module: a
unit section gives the inverse.  A linear functor is recovered as the action after the unit
section is the identity, and a bilinear one as the identity of the domain retracts coherently to
the unit sections (Lurie, *Higher algebra*, Proposition 4.4.3.16).

## Main results

* `InfinityCat.IsUnitSection.isCocontinuousModuleFunctor_comp`
* `InfinityCat.IsSelfAction.isEquivalence_bilinearRestriction`
* `InfinityCat.IsPresentableCommutativeModule.exists_selfAction_isEquivalence`
* `InfinityCat.IsSelfAction.isUniversalBilinear`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M E : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {sE : E ⟶ NMarked.{u} Unit} {rE : E ⟶ V}

namespace IsUnitSection

variable {i : M ⟶ selfDomain q s r}

/-- A bilinear functor out of the algebra and a module, after a unit section, is a
colimit-preserving linear functor. -/
theorem isCocontinuousModuleFunctor_comp (h : IsCommutativeModule q s r) (hi : IsUnitSection i)
    (hE : IsPresentableCommutativeModule.{w} q sE rE) {F : selfDomain q s r ⟶ E}
    (hF : modulePairs.IsBilinearFunctor.{w} (selfModule.toBase q) (selfModule.toAlgebra q) s r
      sE rE F) :
    IsCocontinuousModuleFunctor.{w} s r sE rE (i ≫ F) := by
  obtain ⟨hFr, hFs, hFc, H, hH, hHF⟩ := modulePairs.isBilinearFunctor_iff.1 hF
  have hb : (i ≫ F) ≫ sE = s := by
    rw [Category.assoc, hFs, reassoc_of% hi.1]
    refine (congrArg (s ≫ ·) ?_).trans (Category.comp_id s)
    exact congrArg nerveMap ((MarkedFin.relabel_comp MarkedFin.asSecondIndex NMarked.keepBoth some
      fun _ => by simp [MarkedFin.asSecondIndex, NMarked.keepBoth]).trans
        (MarkedFin.relabel_some some fun _ => rfl))
  refine ⟨?_, hb, fun e he => hFc _ (hi.isCoCartesianEdge_map h e he), ?_⟩
  · rw [Category.assoc, hFr, ← bilinearDomain.sndVar_comp_algebra, reassoc_of% hi.2.1]
  let X := (fibre s (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u})
  let i₀ : X ⟶ fibre (selfDomain.toBase q s r) (NMarked.pt.{u} (ι := Fin 2) 0) :=
    fibreMapOver (NMarked.relabel MarkedFin.asSecondIndex) i hi.1 (NMarked.pt 0)
  have hι : i₀ ≫ (fibre (selfDomain.toBase q s r) _).ι = (fibre s _).ι ≫ i :=
    fibreMapOver_ι _ _ _ _
  have hsnd : i₀ ≫ selfDomain.fibreSnd q s r 0 = 𝟙 X := by
    refine (cancel_mono (fibre s (NMarked.pt 0)).ι).1 ?_
    refine ((Category.assoc _ _ _).trans (congrArg (i₀ ≫ ·)
      (selfDomain.fibreSnd_ι (q := q) (r := r) 0))).trans ?_
    rw [reassoc_of% hι]
    exact ((congrArg ((fibre s _).ι ≫ ·) hi.2.1).trans (Category.comp_id _)).trans
      (Category.id_comp _).symm
  have e : fibreMap (i ≫ F) hb (NMarked.pt 0) =
      i₀ ≫ fibreMapOver (NMarked.relabel NMarked.keepBoth) F hFs
        (NMarked.pt.{u} (ι := Fin 2) 0) := by
    refine (cancel_mono (fibre sE (NMarked.pt 0)).ι).1 ?_
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans
      (congrArg (i₀ ≫ ·) (fibreMapOver_ι _ _ _ _))).symm
    rw [reassoc_of% hι]
    exact Subcomplex.lift_ι _ _
  obtain ⟨u₀, hu⟩ := hi.exists_areNaturallyEquivalent_const h
  have := hE.1.isCoCartesianFibration.1
  have := h.isCoCartesianFibration.1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre sE (NMarked.pt.{u} (ι := Unit) 0)
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  refine e ▸ preservesSmallColimits_of_areNaturallyEquivalent
    (fun _ hK => hE.hasColimitsOfShape_fibre hK) (hH.2 u₀) ?_
  refine AreNaturallyEquivalent.symm ((hHF.comp_left i₀).trans ?_)
  refine (congrArg (AreNaturallyEquivalent · _)
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ H) (comp_lift i₀ _ _)))).mpr ?_
  refine AreNaturallyEquivalent.comp_right ?_ H
  refine Operators.areNaturallyEquivalent_lift hu ?_
  exact (congrArg (AreNaturallyEquivalent · _) hsnd).mpr (areNaturallyEquivalent_refl _)

end IsUnitSection

namespace IsSelfAction

variable {h : IsCommutativeModule q s r} {act : selfDomain q s r ⟶ M}

/-- **Restriction along the action is an equivalence**: the colimit-preserving linear functors out
of a module are the bilinear functors out of the algebra and the module. -/
theorem isEquivalence_bilinearRestriction (ha : IsSelfAction h act)
    (hA : modulePairs.IsBilinearFunctor.{w} (selfModule.toBase q) (selfModule.toAlgebra q) s r
      s r act)
    (hE : IsPresentableCommutativeModule.{w} q sE rE) :
    IsEquivalence (bilinearRestriction (sE := sE) (rE := rE) hA) := by
  obtain ⟨i, hi⟩ := IsUnitSection.exists_unitSection h
  obtain ⟨hEc, -⟩ := id hE
  have : Quasicategory E := hEc.isIsofibration.1
  have := hEc.innerFibration_lift
  have : InnerFibration hEc.toAlgebraOver := hEc.isIsofibration.2.2.1
  let mB : selfDomain q s r ⟶ NMarked.{u} Unit ⊗ V :=
    lift (selfDomain.toBase q s r ≫ NMarked.relabel NMarked.keepBoth) (selfDomain.toAlgebra q s r)
  have hiact : (i ≫ act) ≫ s = s ∧ (i ≫ act) ≫ r = r := by
    obtain ⟨θ, hθ₀, hθ₁, hθ, -⟩ :=
      (ha.areNaturallyEquivalentOver_comp hi).exists_invertibleTransformation
    have hθ' := congrArg (ι₁ ≫ ·) hθ
    rw [reassoc_of% hθ₁, ι₁_fst_assoc] at hθ'
    have hs' := congrArg (· ≫ pullback.snd q NMarked.collapse) hθ'
    have hr' := congrArg (· ≫ pullback.fst q NMarked.collapse) hθ'
    simp only [Category.assoc, h.toAlgebraOver_snd] at hs'
    simp only [Category.assoc, pullback.lift_fst] at hr'
    exact ⟨(Category.assoc _ _ _).trans hs'.symm, (Category.assoc _ _ _).trans hr'.symm⟩
  have hiB : i ≫ mB = lift s r := by
    have e₁ := hiact.1
    have e₂ := hiact.2
    rw [Category.assoc, ha.comp_base] at e₁
    rw [Category.assoc, ha.comp_algebra] at e₂
    rw [comp_lift, e₁, e₂]
  let S : (modulePairs.bilinearFunctors.{w} (selfModule.toBase q) (selfModule.toAlgebra q) s r
      sE rE : SSet.{u}) ⟶ cocontinuousModuleFunctors.{w} s r sE rE :=
    sectionsPrecomposition (π := lift sE rE) (m := lift s r) (n := mB)
      (P := IsCocontinuousModuleFunctor.{w} s r sE rE)
      (Q := modulePairs.IsBilinearFunctor.{w} (selfModule.toBase q) (selfModule.toAlgebra q) s r
        sE rE)
      hiB fun _ _ hG => hi.isCocontinuousModuleFunctor_comp h hE hG
  have : Quasicategory (cocontinuousModuleFunctors.{w} s r sE rE : SSet.{u}) :=
    quasicategory_sectionsWith (π := lift sE rE) (m := lift s r)
      (IsCocontinuousModuleFunctor.{w} s r sE rE)
  have : Quasicategory
      (modulePairs.bilinearFunctors.{w} (selfModule.toBase q) (selfModule.toAlgebra q) s r sE rE :
        SSet.{u}) :=
    quasicategory_sectionsWith (π := lift sE rE) (m := mB)
      (modulePairs.IsBilinearFunctor.{w} (selfModule.toBase q) (selfModule.toAlgebra q) s r sE rE)
  refine ⟨inferInstance, inferInstance, S, AreNaturallyEquivalent.symm ?_,
    AreNaturallyEquivalent.symm ?_⟩
  · -- the action after the unit section is the identity
    obtain ⟨θ, hθ₀, hθ₁, hθ, hθi⟩ :=
      (ha.areNaturallyEquivalentOver_comp hi).exists_invertibleTransformation
    let X := cocontinuousModuleFunctors.{w} s r sE rE
    let ev : M ⊗ (X : SSet.{u}) ⟶ E := MonoidalClosed.uncurry X.ι
    have hev : ev ≫ lift sE rE = fst _ _ ≫ lift s r :=
      uncurry_sections_comp (π := lift sE rE) (u := lift s r) (Subcomplex.homOfLE inf_le_left)
    have hev' : ∀ x : (X : SSet.{u}) _⦋0⦌, (homVertexEquiv M E).symm x.1 =
        lift (𝟙 M) (SSet.const x) ≫ ev := fun x =>
      homVertexEquiv_symm_app_eq_lift_comp_uncurry X.ι x
    let τ : (M ⊗ (X : SSet.{u})) ⊗ Δ[1] ⟶ (M ⊗ Δ[1]) ⊗ (X : SSet.{u}) :=
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
    refine areNaturallyEquivalent_sectionsWith (π := lift sE rE) (m := lift s r)
      (P := IsCocontinuousModuleFunctor.{w} s r sE rE) (τ ≫ θ ▷ _ ≫ ev) ?_ ?_ ?_ fun k => ?_
    · have e : ι₀ ≫ τ ≫ θ ▷ (X : SSet.{u}) = (i ≫ act) ▷ (X : SSet.{u}) := by
        rw [← hθ₀, comp_whiskerRight, ← Category.assoc]
        exact congrArg (· ≫ θ ▷ _)
          (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
      rw [reassoc_of% e]
      change _ = MonoidalClosed.uncurry ((X.ι ≫ (MonoidalClosed.pre act).app E) ≫
        (MonoidalClosed.pre i).app E)
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app,
        comp_whiskerRight_assoc]
    · have e : ι₁ ≫ τ ≫ θ ▷ (X : SSet.{u}) = 𝟙 _ := by
        rw [← id_whiskerRight, ← hθ₁, comp_whiskerRight, ← Category.assoc]
        exact congrArg (· ≫ θ ▷ _)
          (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
      rw [reassoc_of% e]
      exact congrArg MonoidalClosed.uncurry (Category.id_comp X.ι).symm
    · have hθs : θ ≫ s = fst M Δ[1] ≫ (i ≫ act) ≫ s := by
        simpa only [Category.assoc, h.toAlgebraOver_snd] using
          congrArg (· ≫ pullback.snd q NMarked.collapse) hθ
      have hθr : θ ≫ r = fst M Δ[1] ≫ (i ≫ act) ≫ r := by
        simpa only [Category.assoc, pullback.lift_fst] using
          congrArg (· ≫ pullback.fst q NMarked.collapse) hθ
      have e : θ ≫ lift s r = fst M Δ[1] ≫ lift s r := by
        rw [comp_lift, comp_lift, hθs, hθr, hiact.1, hiact.2]
      simp only [Category.assoc, hev, whiskerRight_fst_assoc, τ, lift_fst_assoc, e]
      rfl
    · obtain ⟨k, x⟩ := k
      refine isInvertibleEdge_of_edge_eq ?_ ((hθi k).map ((homVertexEquiv M E).symm x.1))
      change ((homVertexEquiv M E).symm x.1).app _ (SSet.yonedaEquiv _) = _
      rw [← SSet.yonedaEquiv_comp, hev', ← Category.assoc]
      refine congrArg SSet.yonedaEquiv ?_
      simp only [← Category.assoc]
      exact congrArg (· ≫ ev) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · -- the domain retracts to the unit sections
    obtain ⟨σ, hσ, ζ, hζs, hζr, hζ₀, hζc, hact⟩ := id ha
    obtain ⟨η, hηb, hηs, hη₀, hη₁, hηc⟩ := hi.exists_retraction h hσ
    let X := modulePairs.bilinearFunctors.{w} (selfModule.toBase q) (selfModule.toAlgebra q) s r
      sE rE
    let ev : selfDomain q s r ⊗ (X : SSet.{u}) ⟶ E := MonoidalClosed.uncurry X.ι
    have hev : ev ≫ lift sE rE = fst _ _ ≫ mB :=
      uncurry_sections_comp (π := lift sE rE) (u := mB) (Subcomplex.homOfLE inf_le_left)
    have hevs : ev ≫ sE =
        fst _ _ ≫ selfDomain.toBase q s r ≫ NMarked.relabel NMarked.keepBoth := by
      simpa [mB] using congrArg (· ≫ fst _ _) hev
    have hevr : ev ≫ rE = fst _ _ ≫ selfDomain.toAlgebra q s r := by
      simpa [mB] using congrArg (· ≫ snd _ _) hev
    have hev' : ∀ x : (X : SSet.{u}) _⦋0⦌, (homVertexEquiv _ E).symm x.1 =
        lift (𝟙 _) (SSet.const x) ≫ ev := fun x =>
      homVertexEquiv_symm_app_eq_lift_comp_uncurry X.ι x
    let τ : (selfDomain q s r ⊗ (X : SSet.{u})) ⊗ Δ[1] ⟶
        (selfDomain q s r ⊗ Δ[1]) ⊗ (X : SSet.{u}) :=
      lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
    have hτ : ∀ (j : selfDomain q s r ⟶ selfDomain q s r ⊗ Δ[1])
        (j' : selfDomain q s r ⊗ (X : SSet.{u}) ⟶ (selfDomain q s r ⊗ (X : SSet.{u})) ⊗ Δ[1])
        (_ : j' ≫ τ = j ▷ _) (φ : selfDomain q s r ⊗ Δ[1] ⟶ selfDomain q s r),
        j' ≫ τ ≫ φ ▷ _ ≫ ev = (j ≫ φ) ▷ _ ≫ ev := fun j j' hj φ => by
      rw [reassoc_of% hj, comp_whiskerRight_assoc]
    have hτ₀ : (ι₀ : selfDomain q s r ⊗ (X : SSet.{u}) ⟶ _) ≫ τ = ι₀ ▷ _ :=
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
    have hτ₁ : (ι₁ : selfDomain q s r ⊗ (X : SSet.{u}) ⟶ _) ≫ τ = ι₁ ▷ _ :=
      SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
    have hcomp : ∀ (φ : selfDomain q s r ⊗ Δ[1] ⟶ selfDomain q s r),
        (∀ b, IsCoCartesianEdge (selfDomain.toBase q s r)
          (SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ φ))) →
        ∀ k, IsCoCartesianEdge sE
          (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ τ ≫ φ ▷ _ ≫ ev)) := by
      rintro φ hφ ⟨b, x⟩
      have hx := ((vertex_mem_fullSubcomplex_iff _).1 x.2.2).2.choose_spec.1
      refine Eq.mp (congrArg (IsCoCartesianEdge sE) ?_) (hx _ (hφ b))
      rw [← SSet.yonedaEquiv_comp, hev', ← Category.assoc]
      refine congrArg SSet.yonedaEquiv ?_
      simp only [← Category.assoc]
      exact congrArg (· ≫ ev) (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    have hs : η ≫ selfDomain.toBase q s r ≫ NMarked.relabel NMarked.keepBoth =
        (ζ ≫ i) ≫ selfDomain.toBase q s r ≫ NMarked.relabel NMarked.keepBoth := by
      have e₁ := hiact.1
      rw [Category.assoc, ha.comp_base] at e₁
      rw [Category.assoc, e₁, hζs, reassoc_of% hηb]
      exact congrArg (selfDomain.toBase q s r ▷ Δ[1] ≫ ·) NMarked.promotedToFirst_keepBoth
    have hr : η ≫ selfDomain.toAlgebra q s r = (ζ ≫ i) ≫ selfDomain.toAlgebra q s r := by
      have e₂ := hiact.2
      rw [Category.assoc, ha.comp_algebra] at e₂
      rw [Category.assoc, e₂, hζr]
      refine (congrArg (η ≫ ·) (bilinearDomain.sndVar_comp_algebra (selfModule.toBase q)
        (selfModule.toAlgebra q) s r).symm).trans ?_
      rw [reassoc_of% hηs]
    have h₀ : AreNaturallyEquivalentOver hEc.toAlgebraOver (ι₀ ≫ τ ≫ η ▷ _ ≫ ev)
        (ι₀ ≫ τ ≫ (ζ ≫ i) ▷ _ ≫ ev) := by
      rw [hτ _ _ hτ₀, hτ _ _ hτ₀, hη₀, ← Category.assoc ι₀ ζ, hζ₀]
      exact areNaturallyEquivalentOver_of_transformation (fst _ _ ≫ _) (ι₀_fst_assoc _ _)
        (ι₁_fst_assoc _ _) (Category.assoc _ _ _) fun k =>
          isInvertibleEdge_of_edge_eq (f := Edge.id _) (component_fst_comp _ k).symm
            (isInvertibleEdge_id _)
    have hends := hEc.areNaturallyEquivalentOver_ends (hcomp η hηc)
      (hcomp (ζ ≫ i) fun b => by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact hi.isCoCartesianEdge_map h _ (hζc b))
      (by simp only [Category.assoc, hevs, whiskerRight_fst_assoc]
          rw [hs, Category.assoc])
      (by simp only [Category.assoc, hevr, whiskerRight_fst_assoc]
          rw [hr, Category.assoc]) h₀
    rw [hτ _ _ hτ₁, hτ _ _ hτ₁, hη₁, ← Category.assoc ι₁ ζ, hact, id_whiskerRight,
      Category.id_comp] at hends
    obtain ⟨Θ, hΘ₀, hΘ₁, hΘ, hΘi⟩ := hends.exists_invertibleTransformation
    refine areNaturallyEquivalent_sectionsWith (π := lift sE rE) (m := mB)
      (P := modulePairs.IsBilinearFunctor.{w} (selfModule.toBase q) (selfModule.toAlgebra q) s r
        sE rE) Θ ?_
      ?_ ?_ hΘi
    · rw [hΘ₀]
      exact congrArg MonoidalClosed.uncurry (Category.id_comp X.ι).symm
    · rw [hΘ₁]
      change _ = MonoidalClosed.uncurry ((X.ι ≫ (MonoidalClosed.pre i).app E) ≫
        (MonoidalClosed.pre act).app E)
      rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app,
        comp_whiskerRight_assoc]
    · have hΘs : Θ ≫ sE = fst _ _ ≫ ev ≫ sE := by
        simpa only [Category.assoc, hEc.toAlgebraOver_snd] using
          congrArg (· ≫ pullback.snd q NMarked.collapse) hΘ
      have hΘr : Θ ≫ rE = fst _ _ ≫ ev ≫ rE := by
        simpa only [Category.assoc, pullback.lift_fst] using
          congrArg (· ≫ pullback.fst q NMarked.collapse) hΘ
      rw [comp_lift, hΘs, hΘr, hevs, hevr]
      simp only [mB, comp_lift]
      rfl

end IsSelfAction

/-- **The unit of the tensor product of modules**: for a module in presentable infinity-categories
some action of the algebra is bilinear and restriction along it identifies, for every such test
module, colimit-preserving linear functors with bilinear ones. -/
theorem IsPresentableCommutativeModule.exists_selfAction_isEquivalence
    (hM : IsPresentableCommutativeModule.{w} q s r) :
    ∃ (act : selfDomain q s r ⟶ M)
      (hA : modulePairs.IsBilinearFunctor.{w} (selfModule.toBase q) (selfModule.toAlgebra q) s r
        s r act),
      IsSelfAction hM.1 act ∧ ∀ (E : SSet.{u}) (sE : E ⟶ NMarked.{u} Unit) (rE : E ⟶ V),
        IsPresentableCommutativeModule.{w} q sE rE →
          IsEquivalence (bilinearRestriction (sE := sE) (rE := rE) hA) := by
  obtain ⟨act, ha⟩ := IsSelfAction.exists_action hM.1
  exact ⟨act, ha.isBilinearFunctor hM, ha,
    fun E sE rE hE => ha.isEquivalence_bilinearRestriction _ hE⟩

/-- The action of the algebra on a module in presentable infinity-categories exhibits the module
as the tensor product of the algebra and itself. -/
theorem IsSelfAction.isUniversalBilinear
    (hV : IsPresentableCommutativeModule.{w} q (selfModule.toBase q) (selfModule.toAlgebra q))
    (hM : IsPresentableCommutativeModule.{w} q s r) {act : selfDomain q s r ⟶ M}
    (ha : IsSelfAction hM.1 act) :
    IsUniversalBilinear.{w} q (selfModule.toBase q) (selfModule.toAlgebra q) s r s r act :=
  (isUniversalBilinear_iff (ha.isBilinearFunctor hM)).2
    ⟨hV, hM, hM, fun _ _ _ hE => ha.isEquivalence_bilinearRestriction _ hE⟩

end InfinityCat
