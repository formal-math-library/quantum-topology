import Canon.Lemmas.InfinityCat.TransportTensor
import Canon.Lemmas.FurtherNotions.SelfModule.ActionFunctors
import Canon.Lemmas.FurtherNotions.SelfModule.Restriction

/-!
# Restriction of modules in presentable infinity-categories

A module in presentable infinity-categories restricts, along a symmetric monoidal functor that
preserves small colimits, to such a module over the source of the functor.

See more: Lurie, *Higher algebra*, Section 4.8.4.

## Main results

* `FurtherNotions.isPresentableCommutativeModule_restrictAlong`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

/-- A functor of two variables that becomes, after an equivalence, one that preserves colimits in
each variable, with a colimit-preserving functor put into its first and an equivalence into its
second variable, preserves them. -/
theorem preservesColimitsInEachVariable_of_preservesSmallColimits {A M B Y Z Z' : SSet.{u}}
    [Quasicategory A] [Quasicategory M] [Quasicategory B] [Quasicategory Z] [Quasicategory Z']
    (hZ' : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Z')
    {T' : B ⊗ Y ⟶ Z'} (hT' : PreservesColimitsInEachVariable.{w} T') {T : A ⊗ M ⟶ Z}
    {a : A ⟶ B} (ha : SSet.PreservesSmallColimits.{w} a) {b : M ⟶ Y} (hb : IsEquivalence b)
    {c : Z ⟶ Z'} (hc : IsEquivalence c) (h : AreNaturallyEquivalent (T ≫ c) ((a ⊗ₘ b) ≫ T')) :
    PreservesColimitsInEachVariable.{w} T := by
  have : Quasicategory Y := hb.2.1
  refine ⟨fun m => preservesSmallColimits_of_comp_isEquivalence hc ?_,
    fun x => preservesSmallColimits_of_comp_isEquivalence hc ?_⟩
  · have e : lift (𝟙 A) (SSet.const m) ≫ (a ⊗ₘ b) ≫ T' =
        a ≫ lift (𝟙 B) (SSet.const (b.app _ m)) ≫ T' := by
      rw [lift_map_assoc, ← Category.assoc a, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    have := h.comp_left (lift (𝟙 A) (SSet.const m))
    rw [e, ← Category.assoc] at this
    exact preservesSmallColimits_of_areNaturallyEquivalent hZ'
      (PresentableObj.preservesSmallColimits_comp ha (hT'.1 _)) this.symm
  · have e : lift (SSet.const x) (𝟙 M) ≫ (a ⊗ₘ b) ≫ T' =
        b ≫ lift (SSet.const (a.app _ x)) (𝟙 Y) ≫ T' := by
      rw [lift_map_assoc, ← Category.assoc b, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    have := h.comp_left (lift (SSet.const x) (𝟙 M))
    rw [e, ← Category.assoc] at this
    exact preservesSmallColimits_of_areNaturallyEquivalent hZ'
      (PresentableObj.preservesSmallColimits_comp hb.preservesSmallColimits (hT'.2 _)) this.symm

variable {V W M : SSet.{u}} {q : V ⟶ NFin.{u}} {qW : W ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit}
  {r : M ⟶ V} {f : W ⟶ V}

/-- **A module in presentable infinity-categories restricts to one** along a symmetric monoidal
functor that preserves small colimits. -/
theorem isPresentableCommutativeModule_restrictAlong
    (h : IsPresentableCommutativeModule.{w} q s r) (hW : IsSymmetricMonoidal qW)
    (hF : IsSymMonFunctor qW q f)
    (hf : SSet.PreservesSmallColimits.{w} (fibreMap f hF.1 (NFin.pt.{u} 1))) :
    IsPresentableCommutativeModule.{w} qW (pullback.fst r f ≫ s) (pullback.snd r f) := by
  obtain ⟨hM, -⟩ := id h
  have hm := isCommutativeModule_restrictAlong hM hW hF
  have hs := hM.isCoCartesianFibration
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hs.1
  have := hm.isCoCartesianFibration.1
  have := hW.isCoCartesianFibration.1
  have := hM.isSymmetricMonoidal.isCoCartesianFibration.1
  have := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre (pullback.fst r f ≫ s) (NMarked.pt.{u} (ι := Unit) m)
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (underlying qW : SSet.{u}) := quasicategory_fibre _ _
  have hE := isEquivalence_fibreMap_restrictAlong hM hW hF
  let P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q :=
    fibreMapOver NMarked.collapse r hM.comp_eq (NMarked.pt 1)
  let P' : (fibre (pullback.fst r f ≫ s) (NMarked.pt 1) : SSet.{u}) ⟶ underlying qW :=
    fibreMapOver NMarked.collapse (pullback.snd r f) hm.comp_eq (NMarked.pt 1)
  obtain ⟨⟨_, hp⟩, hT⟩ :=
    (isPresentableCommutativeModule_iff hM (P := P) (Subcomplex.lift_ι _ _)).1 h
  refine (isPresentableCommutativeModule_iff hm (P := P') (Subcomplex.lift_ι _ _)).2
    ⟨⟨inferInstance, hE.isPresentable_iff.2 hp⟩, fun F' D' T' hF' hD' hDT' => ?_⟩
  obtain ⟨F, hFs, -, -, Q, hQ, -⟩ := hM.segal 1
  obtain ⟨D, hD⟩ : ∃ D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0), _ :=
    hs.exists_isAssociatedFunctor (nerve.edgeMk (fun _ => MarkedPos.marked () :
      MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0))
  -- the action on the module, as a functor of two variables
  have hDT : AreNaturallyEquivalent D (lift P F ≫ Q ≫ D) := by
    have := hQ.comp_right D
    rwa [Category.id_comp, Category.assoc] at this
  obtain ⟨F₁, hF₁, hE₁⟩ := hm.segal 1
  have hE' : IsEquivalence (lift P' F') := by
    have := hE₁.2.1
    exact hE₁.of_areNaturallyEquivalent ((areNaturallyEquivalent_refl _).prod_lift
      (IsAssociatedFunctor.areNaturallyEquivalent hm.isCoCartesianFibration rfl hF₁ hF'))
  refine preservesColimitsInEachVariable_of_preservesSmallColimits
    (fun K hK => hp.hasColimitsOfShape hK) (hT F D (Q ≫ D) hFs hD hDT) hf hE hE
    (hE'.cancel_left ?_)
  have e : P' ≫ fibreMap f hF.1 (NFin.pt.{u} 1) =
      fibreMap (pullback.fst r f) (q := s) rfl (NMarked.pt 1) ≫ P := by
    have h₁ : fibreMap f hF.1 (NFin.pt.{u} 1) ≫ (underlying q).ι = (underlying qW).ι ≫ f :=
      Subcomplex.lift_ι _ _
    have h₂ : P ≫ (underlying q).ι = (fibre s (NMarked.pt 1)).ι ≫ r := Subcomplex.lift_ι _ _
    have h₃ : P' ≫ (underlying qW).ι =
        (fibre (pullback.fst r f ≫ s) (NMarked.pt 1)).ι ≫ pullback.snd r f :=
      Subcomplex.lift_ι _ _
    have h₄ : fibreMap (pullback.fst r f) (q := s) rfl (NMarked.pt 1) ≫
        (fibre s (NMarked.pt 1)).ι =
          (fibre (pullback.fst r f ≫ s) (NMarked.pt 1)).ι ≫ pullback.fst r f :=
      Subcomplex.lift_ι _ _
    rw [← cancel_mono (underlying q).ι, Category.assoc, h₁, reassoc_of% h₃, Category.assoc, h₂,
      reassoc_of% h₄, pullback.condition]
  have h₁ := (areNaturallyEquivalent_restrictAlong hM hW hF (x := NMarked.pt 1)
    (y := NMarked.pt 0) hD' hD).trans
      (hDT.comp_left (fibreMap (pullback.fst r f) (q := s) rfl (NMarked.pt 1)))
  rw [comp_lift_assoc, ← e] at h₁
  have h₂ := (((areNaturallyEquivalent_refl (P' ≫ fibreMap f hF.1 (NFin.pt.{u} 1))).prod_lift
    (areNaturallyEquivalent_restrictAlong hM hW hF (x := NMarked.pt 1) (y := NMarked.pt 0)
      hF' hFs)).comp_right (Q ≫ D)).symm
  rw [lift_map_assoc, ← Category.assoc]
  exact ((hDT'.comp_right _).symm.trans h₁).trans h₂

end FurtherNotions
