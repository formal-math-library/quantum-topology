import Canon.Lemmas.DerivedGeometry.ShiftInverse
import Canon.Lemmas.InfinityCat.PresentableTensor.Reflects
import Canon.Lemmas.InfinityCat.PrLLimits.ArrowEnds
import Canon.Lemmas.FurtherNotions.SelfModule.ActionFunctors
import Canon.Lemmas.FurtherNotions.SelfModule.Restriction

/-!
# Modules over equivalent algebras

A module over a symmetric monoidal infinity-category is one over the base of every symmetric
monoidal trivial fibration out of it, and the same for modules in presentable infinity-categories.

See more: Lurie, *Higher algebra*, Section 4.5.1.

## Main results

* `FurtherNotions.isIsofibration_of_rlp`
* `FurtherNotions.isCommutativeModule_comp`
* `FurtherNotions.isPresentableCommutativeModule_comp`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

/-- A trivial fibration of infinity-categories is an equivalence. -/
theorem isEquivalence_of_rlp {X Y : SSet.{u}} [Quasicategory Y] {F : X ⟶ Y}
    (hF : (MorphismProperty.monomorphisms SSet.{u}).rlp F) : IsEquivalence F := by
  have := quasicategory_of_trivialFibrations hF
  exact isEquivalence_of_trivialFibration _ fun n =>
    hF _ (MorphismProperty.monomorphisms.infer_property _)

/-- A trivial fibration of infinity-categories is an isofibration. -/
theorem isIsofibration_of_rlp {X Y : SSet.{u}} [Quasicategory Y] {F : X ⟶ Y}
    (hF : (MorphismProperty.monomorphisms SSet.{u}).rlp F) : InfinityCat.IsIsofibration F := by
  have hX := quasicategory_of_trivialFibrations hF
  refine ⟨hX, inferInstance, ⟨?_⟩, fun x y f hf => ?_⟩
  · rintro _ _ _ ⟨i, h₀, hn⟩
    exact hF _ (MorphismProperty.monomorphisms.infer_property _)
  · obtain ⟨x', rfl⟩ : ∃ x', F.app _ x' = y := by
      have := hF _ (MorphismProperty.monomorphisms.infer_property
        (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
      have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι F
          (SSet.yonedaEquiv.symm y) := ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
      exact ⟨SSet.yonedaEquiv sq.lift, by
        rw [← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]⟩
    obtain ⟨e, he⟩ := exists_edge_lift_of_rlp hF f
    refine ⟨x', e, ?_, he⟩
    have h : Y.IsInvertibleEdge (F.app _ e.edge) := hf.map fun I => I.ofEq he.symm
    exact ((isEquivalence_of_rlp hF).isInvertibleEdge_of_app h).map fun I => I.ofEq rfl

variable {V W M : SSet.{u}} {q : V ⟶ NFin.{u}} {qW : W ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}
  {r : M ⟶ V} {t : V ⟶ W}

/-- The fibres of a trivial fibration over a base are trivial fibrations. -/
theorem rlp_fibreMap (ht : (MorphismProperty.monomorphisms SSet.{u}).rlp t) (h : t ≫ qW = q)
    (x : NFin.{u} _⦋0⦌) : (MorphismProperty.monomorphisms SSet.{u}).rlp (fibreMap t h x) :=
  MorphismProperty.of_isPullback (P := (MorphismProperty.monomorphisms SSet.{u}).rlp)
    (isPullback_fibreMap_ι t h x) ht

/-- **A module over a symmetric monoidal infinity-category is one over an equivalent one.** -/
theorem isCommutativeModule_comp (h : IsCommutativeModule q s r) (hW : IsSymmetricMonoidal qW)
    (hF : IsSymMonFunctor q qW t) (ht : (MorphismProperty.monomorphisms SSet.{u}).rlp t) :
    IsCommutativeModule qW s (r ≫ t) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback qW
    (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u})) hW.isCoCartesianFibration).1
  have : Quasicategory (algebraOverMarked qW Unit) :=
    quasicategory_of_innerFibration (pullback.snd _ _)
  have e : (r ≫ t) ≫ qW = s ≫ NMarked.collapse := by rw [Category.assoc, hF.1, h.comp_eq]
  refine ⟨hW, e, ?_, h.isCoCartesianFibration, fun x hx => hF.2 _ (h.isCoCartesianEdge_map x hx),
    fun n => ?_⟩
  · have sq : IsPullback (mapOverMarked hF.1) (pullback.fst q NMarked.collapse)
        (pullback.fst qW NMarked.collapse) t := by
      refine IsPullback.of_right (t := (IsPullback.of_hasPullback qW NMarked.collapse).flip) ?_ ?_
      · refine (congrArg₂ (fun a b => IsPullback a _ _ b) ?_ hF.1).mpr
          (IsPullback.of_hasPullback q NMarked.collapse).flip
        exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
      · exact pullback.lift_fst _ _ _
    have hm : pullback.lift (r ≫ t) s e = pullback.lift r s h.comp_eq ≫ mapOverMarked hF.1 := by
      refine pullback.hom_ext ?_ ?_
      · simp [mapOverMarked, pullback.lift_fst, pullback.lift_fst_assoc]
      · simp [mapOverMarked, pullback.lift_snd]
    rw [hm]
    exact h.isIsofibration.trans (isIsofibration_of_rlp (MorphismProperty.of_isPullback
      (P := (MorphismProperty.monomorphisms SSet.{u}).rlp) sq.flip ht))
  · obtain ⟨F, hF', hE⟩ := h.segal n
    refine ⟨F, hF', ?_⟩
    have := h.isCoCartesianFibration.1
    have := hW.isCoCartesianFibration.1
    have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
    have := fun x => quasicategory_fibre qW x
    have ht₁ := (isEquivalence_of_rlp (rlp_fibreMap ht hF.1
      ((NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}).app _ (NMarked.pt n)))).whiskerRight
      (fibre s (NMarked.pt.{u} (ι := Unit) 0) : SSet.{u})
    refine (congrArg IsEquivalence ?_).mp (hE.comp ht₁)
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine (cancel_mono (fibre qW _).ι).1 ?_
      simp [fibreMapOver, fibreMap]
    · simp

/-- **A module in presentable infinity-categories is one over an equivalent algebra.** -/
theorem isPresentableCommutativeModule_comp (h : IsPresentableCommutativeModule.{w} q s r)
    (hW : IsSymmetricMonoidal qW) (hF : IsSymMonFunctor q qW t)
    (ht : (MorphismProperty.monomorphisms SSet.{u}).rlp t) :
    IsPresentableCommutativeModule.{w} qW s (r ≫ t) := by
  obtain ⟨hm, -⟩ := id h
  have hm' := isCommutativeModule_comp hm hW hF ht
  have := hm.isCoCartesianFibration.1
  have := hm.isSymmetricMonoidal.isCoCartesianFibration.1
  have := hW.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) 0)
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (underlying qW : SSet.{u}) := quasicategory_fibre _ _
  let P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q :=
    fibreMapOver NMarked.collapse r hm.comp_eq (NMarked.pt 1)
  let t₁ : (underlying q : SSet.{u}) ⟶ underlying qW := fibreMap t hF.1 (NFin.pt 1)
  have ht₁ : IsEquivalence t₁ := isEquivalence_of_rlp (rlp_fibreMap ht hF.1 (NFin.pt 1))
  rw [isPresentableCommutativeModule_iff hm (P := P) (Subcomplex.lift_ι _ _)] at h
  have hP : (P ≫ t₁) ≫ (underlying qW).ι = (fibre s (NMarked.pt 1)).ι ≫ r ≫ t := by
    rw [Category.assoc, show t₁ ≫ (underlying qW).ι = (underlying q).ι ≫ t from
      Subcomplex.lift_ι _ _, ← Category.assoc, show P ≫ (underlying q).ι = _ ≫ r from
        Subcomplex.lift_ι _ _, Category.assoc]
  rw [isPresentableCommutativeModule_iff hm' hP]
  obtain ⟨⟨hq, hp⟩, hT⟩ := h
  refine ⟨⟨hq, hp⟩, fun F D T hF' hD hDT => ?_⟩
  have hT₁ := hT F D (t₁ ▷ _ ≫ T) hF' hD (by rwa [lift_whiskerRight_assoc])
  obtain ⟨-, -, t₂, h₁, h₂⟩ := id ht₁
  refine preservesColimitsInEachVariable_of_isEquivalence
    (fun K hK => hp.hasColimitsOfShape hK) hT₁ (a := t₂)
    ⟨inferInstance, inferInstance, t₁, h₂.symm, h₁.symm⟩
    (isEquivalence_of_isIso (𝟙 (fibre s (NMarked.pt 0) : SSet.{u})))
    (isEquivalence_of_isIso (𝟙 (fibre s (NMarked.pt 0) : SSet.{u}))) ?_
  have e : (t₂ ⊗ₘ 𝟙 (fibre s (NMarked.pt 0) : SSet.{u})) ≫ t₁ ▷ _ ≫ T =
      lift (fst _ _ ≫ t₂ ≫ t₁) (snd _ _) ≫ T := by
    rw [← Category.assoc]
    refine congrArg (· ≫ T) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
    · simp
    · simp
  rw [e, Category.comp_id]
  have := ((h₂.comp_left (fst (underlying qW : SSet.{u})
    (fibre s (NMarked.pt 0) : SSet.{u}))).prod_lift
      (areNaturallyEquivalent_refl (snd _ _))).comp_right T
  rw [Category.comp_id, lift_fst_snd, Category.id_comp] at this
  exact this.symm

end FurtherNotions
