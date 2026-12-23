import Canon.Lemmas.FurtherNotions.SelfModule.ChangeOfAlgebra
import Canon.Lemmas.FurtherNotions.SelfModule.RestrictPresentable

/-!
# Actions that preserve small colimits

A module over a symmetric monoidal infinity-category acts by letting one point go to the marked
one.  The action preserves small colimits in each variable when these functors do.  In particular a
symmetric monoidal functor that preserves small colimits makes its target, if the tensor product
there preserves them in each variable, a module whose action preserves them in each variable.

See more: Lurie, *Higher algebra*, Sections 4.5.1 and 4.8.1.

## Main results

* `InfinityCat.IsCommutativeModule.preservesColimitsInEachVariable`
* `InfinityCat.functorModule.preservesColimitsInEachVariable`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat FurtherNotions

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- The action of a module preserves small colimits in each variable if letting one point go to
the marked one does, as a functor of the object of `V` and of the object of the module. -/
theorem IsCommutativeModule.preservesColimitsInEachVariable (h : IsCommutativeModule q s r)
    {P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q}
    (hP : P ≫ (underlying q).ι = (fibre s (NMarked.pt 1)).ι ≫ r)
    (hcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (fibre s (NMarked.pt 0) : SSet.{u}))
    (hT : ∀ (F D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0))
      (T : (underlying q : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) ⟶
        fibre s (NMarked.pt 0)),
      IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) F →
      IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
        MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D →
      AreNaturallyEquivalent D (lift P F ≫ T) → PreservesColimitsInEachVariable.{w} T)
    {T' : (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) ⊗
      (tensoredUnderlying (associativeMonoidal q)
        (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) : SSet.{u}) ⟶
          tensoredUnderlying (associativeMonoidal q)
            (commutativeModuleRestrictionToMonoidal q s r h.comp_eq)}
    (hT' : IsActionFunctor (associativeMonoidal q)
      (commutativeModuleRestrictionToMonoidal q s r h.comp_eq) T') :
    PreservesColimitsInEachVariable.{w} T' := by
  let r' := commutativeModuleRestrictionToMonoidal q s r h.comp_eq
  have hl := h.isLeftTensored
  have hc := h.isSymmetricMonoidal.isCoCartesianFibration
  have hs := h.isCoCartesianFibration
  have sq : IsPullback (pullback.fst s NMarked.cut.{u}) (r' ≫ associativeMonoidal q) s
      NMarked.cut := by
    rw [show r' ≫ associativeMonoidal q = pullback.snd _ _ from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have sqq := IsPullback.of_hasPullback q (NDelta.cut.{u} 1)
  have hv₀ : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌) = NMarked.pt 0 :=
    ComposableArrows.ext₀ rfl
  have hv₁ : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋1⦌) = NMarked.pt 1 :=
    ComposableArrows.ext₀ rfl
  obtain ⟨e₀, he₀⟩ := exists_fibre_iso_of_isPullback sq hv₀
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sq hv₁
  obtain ⟨c, hc'⟩ := exists_fibre_iso_of_isPullback sqq (s := NDelta.pt fun _ : Fin 1 => ⦋1⦌)
    (v := NFin.pt 1) (ComposableArrows.ext₀ rfl)
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have := hs.1
  have := hl.isCoCartesianFibration.1
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have : Quasicategory (tensoredUnderlying (associativeMonoidal q) r' : SSet.{u}) :=
    quasicategory_fibre _ _
  have hA : Quasicategory (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) := by
    have : InnerFibration (associativeMonoidal q) :=
      Straightening.innerFibration_of_isPullback sqq hc.1
    exact quasicategory_fibre _ _
  have hPe : fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌) ≫ c.hom = e₁.hom ≫ P := by
    refine (cancel_mono (underlying q).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (fibreMap r' rfl _ ≫ ·) hc').trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (e₁.hom ≫ ·) hP).trans
      (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) he₁))))).symm
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst q (NDelta.cut.{u} 1))
      (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).trans ?_))
    exact congrArg ((fibre _ _).ι ≫ ·) (pullback.lift_fst _ _ _)
  obtain ⟨F', D', hF', hD', hDT'⟩ := hT'
  have hi₀ : IsEquivalence e₀.hom := isEquivalence_of_isIso _
  have hF := exists_isAssociatedFunctor_app_of_isPullback sq hs _ _
    OrderedMonoidModule.map_cut_edge_one e₁ he₁ e₀ he₀ hv₁ hv₀ hF'
  have hD := exists_isAssociatedFunctor_app_of_isPullback sq hs _ _
    OrderedMonoidModule.map_cut_edge_zero e₁ he₁ e₀ he₀ hv₁ hv₀ hD'
  have hT₀ := ((tensorIso c e₀).hom_inv_id_assoc (T' ≫ e₀.hom)).symm
  have e : (lift (fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F' ≫ T') ≫ e₀.hom =
      e₁.hom ≫ lift P (e₁.inv ≫ F' ≫ e₀.hom) ≫ (c.inv ⊗ₘ e₀.inv) ≫ T' ≫ e₀.hom :=
    (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) hT₀).trans
      ((lift_map_assoc _ _ _ _ _).trans ((congrArg₂ (fun a b => lift a b ≫ _) hPe
        (e₁.hom_inv_id_assoc _).symm).trans (comp_lift_assoc _ _ _ _).symm)))
  have hT₁ := hT _ _ ((c.inv ⊗ₘ e₀.inv) ≫ T' ≫ e₀.hom) hF hD (by
    have := (hDT'.comp_right e₀.hom).comp_left e₁.inv
    rwa [e, Iso.inv_hom_id_assoc] at this)
  refine preservesColimitsInEachVariable_of_isEquivalence hcol hT₁ (a := c.hom)
    (@isEquivalence_of_isIso _ _ c.hom inferInstance hA) hi₀ hi₀ ?_
  exact (congrArg (AreNaturallyEquivalent _) hT₀.symm).mpr (areNaturallyEquivalent_refl _)

/-- Let `f : W ⟶ C` be a symmetric monoidal functor that preserves small colimits, to a symmetric
monoidal infinity-category whose tensor product does so in each variable, and `t : W ⟶ V` a
symmetric monoidal trivial fibration.  Then `V` acts on `C` preserving small colimits in each
variable. -/
theorem functorModule.preservesColimitsInEachVariable {W V : SSet.{u}} {qW : W ⟶ NFin.{u}}
    {qV : V ⟶ NFin.{u}} {C : SymmetricMonoidalInfinityCategory.{u}}
    (hcol : HasSmallColimits.{w} (underlying C.proj : SSet.{u}))
    (hC : ∀ TC, C.IsTensorProduct TC → PreservesColimitsInEachVariable.{w} TC)
    (hW : IsSymmetricMonoidal qW) {f : W ⟶ C.total} (hF : IsSymMonFunctor qW C.proj f)
    (hf : SSet.PreservesSmallColimits.{w} (fibreMap f hF.1 (NFin.pt 1)))
    (hV : IsSymmetricMonoidal qV) {t : W ⟶ V} (hT : IsSymMonFunctor qW qV t)
    (ht : (MorphismProperty.monomorphisms SSet.{u}).rlp t)
    (h : IsCommutativeModule qV
      (pullback.fst (selfModule.toAlgebra C.proj) f ≫ selfModule.toBase C.proj)
      (pullback.snd (selfModule.toAlgebra C.proj) f ≫ t)) {T'}
    (hT' : IsActionFunctor (associativeMonoidal qV)
      (commutativeModuleRestrictionToMonoidal qV _ _ h.comp_eq) T') :
    PreservesColimitsInEachVariable.{w} T' := by
  have hm := isCommutativeModule_selfModule C.isSymmetricMonoidal
  have hm' := isCommutativeModule_restrictAlong hm hW hF
  have hs := hm.isCoCartesianFibration
  have hs' := hm'.isCoCartesianFibration
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hs.1
  have := hs'.1
  have := hc.1
  have := hW.isCoCartesianFibration.1
  have := hV.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := fun m => quasicategory_fibre (selfModule.toBase C.proj) (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre
    (pullback.fst (selfModule.toAlgebra C.proj) f ≫ selfModule.toBase C.proj)
    (NMarked.pt.{u} (ι := Unit) m)
  have : Quasicategory (underlying C.proj : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (underlying qW : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (underlying qV : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨S, hSe, hS⟩ : ∃ S : (fibre (selfModule.toBase C.proj) (NMarked.pt 0) : SSet.{u}) ⟶
      underlying C.proj, _ := exists_isEquivalence_sources hc 0
  let f₁ : (underlying qW : SSet.{u}) ⟶ underlying C.proj := fibreMap f hF.1 (NFin.pt 1)
  let t₁ : (underlying qW : SSet.{u}) ⟶ underlying qV := fibreMap t hT.1 (NFin.pt 1)
  have ht₁ : IsEquivalence t₁ := isEquivalence_of_rlp (rlp_fibreMap ht hT.1 (NFin.pt 1))
  let P : (fibre (pullback.fst (selfModule.toAlgebra C.proj) f ≫ selfModule.toBase C.proj)
      (NMarked.pt 1) : SSet.{u}) ⟶ underlying qW :=
    fibreMapOver NMarked.collapse (pullback.snd _ f) hm'.comp_eq (NMarked.pt 1)
  let PC : (fibre (selfModule.toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶ underlying C.proj :=
    fibreMapOver NMarked.collapse (selfModule.toAlgebra C.proj) hm.comp_eq (NMarked.pt 1)
  let E := fun n => fibreMap (pullback.fst (selfModule.toAlgebra C.proj) f)
    (q := selfModule.toBase C.proj) rfl (NMarked.pt.{u} (ι := Unit) n)
  have hES : IsEquivalence (E 0 ≫ S) := (isEquivalence_fibreMap_restrictAlong hm hW hF).comp hSe
  obtain ⟨TC, hTC⟩ := FoundationalLemmas.exists_isTensorProduct C
  have hPt : (P ≫ t₁) ≫ (underlying qV).ι = (fibre _ _).ι ≫ pullback.snd _ f ≫ t := by
    rw [Category.assoc, show t₁ ≫ (underlying qV).ι = (underlying qW).ι ≫ t from
      Subcomplex.lift_ι _ _, ← Category.assoc, show P ≫ (underlying qW).ι = _ ≫ _ from
        Subcomplex.lift_ι _ _, Category.assoc]
  refine h.preservesColimitsInEachVariable (P := P ≫ t₁) hPt
    (fun K hK => hasColimitsOfShape_of_isCocomplete (hES.hasSmallColimits_iff.2 hcol) hK)
    (fun F' D' T hF' hD' hDT => ?_) hT'
  · obtain ⟨D, hD⟩ : ∃ D : (fibre (selfModule.toBase C.proj) (NMarked.pt 1) : SSet.{u}) ⟶
        fibre (selfModule.toBase C.proj) (NMarked.pt 0), _ :=
      hs.exists_isAssociatedFunctor (nerve.edgeMk (fun _ => MarkedPos.marked () :
        MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0))
    obtain ⟨F, hF₁⟩ := hs.exists_isAssociatedFunctor (NMarked.forgetEdge.{u} Unit 1)
    have hten := areNaturallyEquivalent_tensor hTC hS (P := PC) (Subcomplex.lift_ι _ _) hF₁ hD
    obtain ⟨-, -, t₂, h₁, h₂⟩ := id ht₁
    obtain ⟨F₀, hF₀, hL⟩ := h.segal 1
    have hPF : IsEquivalence (lift (P ≫ t₁) F') := by
      have e : fibreMapOver NMarked.collapse (pullback.snd (selfModule.toAlgebra C.proj) f ≫ t)
          h.comp_eq (NMarked.pt 1) = P ≫ t₁ := (cancel_mono (underlying qV).ι).1
        ((Subcomplex.lift_ι _ _).trans hPt.symm)
      have := hL.2.1
      rw [← e]
      exact hL.of_areNaturallyEquivalent ((areNaturallyEquivalent_refl _).prod_lift
        (IsAssociatedFunctor.areNaturallyEquivalent hs' rfl hF₀ hF'))
    have hP : P ≫ f₁ = E 1 ≫ PC := by
      refine (cancel_mono (underlying C.proj).ι).1 ?_
      have e₁ : f₁ ≫ (underlying C.proj).ι = (underlying qW).ι ≫ f := Subcomplex.lift_ι _ _
      have e₂ : P ≫ (underlying qW).ι = (fibre _ _).ι ≫ pullback.snd _ f := Subcomplex.lift_ι _ _
      have e₃ : PC ≫ (underlying C.proj).ι = (fibre _ _).ι ≫ selfModule.toAlgebra C.proj :=
        Subcomplex.lift_ι _ _
      have e₄ : E 1 ≫ (fibre _ _).ι = (fibre _ _).ι ≫ pullback.fst _ f := Subcomplex.lift_ι _ _
      rw [Category.assoc, e₁, reassoc_of% e₂, Category.assoc, e₃, reassoc_of% e₄,
        pullback.condition]
    have h₃ : AreNaturallyEquivalent (D' ≫ E 0) (E 1 ≫ D) :=
      areNaturallyEquivalent_restrictAlong hm hW hF hD' hD
    have h₄ : AreNaturallyEquivalent (F' ≫ E 0) (E 1 ≫ F) :=
      areNaturallyEquivalent_restrictAlong hm hW hF hF' hF₁
    refine preservesColimitsInEachVariable_of_isEquivalence
      (fun K hK => hasColimitsOfShape_of_isCocomplete hcol hK)
      ((hC TC hTC).whiskerRight_comp hf) (a := t₂)
      ⟨inferInstance, inferInstance, t₁, h₂.symm, h₁.symm⟩ hES hES (hPF.cancel_left ?_)
    have e₁ : AreNaturallyEquivalent (lift (P ≫ t₁) F' ≫ T ≫ E 0 ≫ S)
        (lift (E 1 ≫ PC) (E 1 ≫ F ≫ S) ≫ TC) := by
      have := (h₃.comp_right S).trans ((Category.assoc (E 1) D S).symm ▸ hten.comp_left (E 1))
      have h₅ := (hDT.comp_right (E 0 ≫ S)).symm
      rw [comp_lift_assoc] at this
      simp only [Category.assoc] at this h₅ ⊢
      exact h₅.trans this
    have e₂ : AreNaturallyEquivalent (E 1 ≫ PC) (((P ≫ t₁) ≫ t₂) ≫ f₁) := by
      have := (h₁.comp_left P).comp_right f₁
      rwa [Category.comp_id, hP, ← Category.assoc P] at this
    have e₃ : AreNaturallyEquivalent (E 1 ≫ F ≫ S) (F' ≫ E 0 ≫ S) := by
      have := h₄.symm.comp_right S
      rwa [Category.assoc, Category.assoc] at this
    refine e₁.trans ?_
    rw [lift_map_assoc, lift_whiskerRight_assoc]
    exact (e₂.prod_lift e₃).comp_right TC

end InfinityCat
