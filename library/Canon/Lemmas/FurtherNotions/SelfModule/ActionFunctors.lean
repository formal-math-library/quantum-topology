import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.OrderedMonoidModule
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.SmallColimits
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Modules in presentable infinity-categories and their action functors

A module over a symmetric monoidal infinity-category acts by letting one point go to the marked
one.  It is a module in presentable infinity-categories exactly when its underlying
infinity-category, the fibre over the empty set, is presentable and these functors of two variables
preserve small colimits in each variable: no restriction along the cut functor is needed to say so.

See more: Lurie, *Higher algebra*, Sections 4.5.1 and 4.8.1.

## Main results

* `FurtherNotions.preservesColimitsInEachVariable_of_isEquivalence`
* `FurtherNotions.isPresentableCommutativeModule_iff`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

/-- A map that preserves small colimits after an equivalence preserves them. -/
theorem preservesSmallColimits_of_comp_isEquivalence {X Y Z : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] [Quasicategory Z] {b : Y ⟶ Z} (hb : IsEquivalence b) {f : X ⟶ Y}
    (h : SSet.PreservesSmallColimits.{w} (f ≫ b)) : SSet.PreservesSmallColimits.{w} f := by
  rw [preservesSmallColimits_iff] at h ⊢
  intro K hK c x hc
  have hx : ι₁ ≫ c ≫ f = SSet.const (f.app _ x) := by
    rw [← Category.assoc, hc.1, const_comp]
  exact (hb.isColimitCocone_comp_iff hx).1 (by
    simpa only [Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply] using
      h K hK c x hc)

/-- A functor of two variables that is, read through equivalences of all three, one that
preserves colimits in each variable preserves them. -/
theorem preservesColimitsInEachVariable_of_isEquivalence {A M B Y Z Z' : SSet.{u}}
    [Quasicategory A] [Quasicategory M] [Quasicategory Z] [Quasicategory Z']
    (hZ' : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Z')
    {T' : B ⊗ Y ⟶ Z'} (hT' : PreservesColimitsInEachVariable.{w} T') {T : A ⊗ M ⟶ Z}
    {a : A ⟶ B} (ha : IsEquivalence a) {b : M ⟶ Y} (hb : IsEquivalence b) {c : Z ⟶ Z'}
    (hc : IsEquivalence c) (h : AreNaturallyEquivalent (T ≫ c) ((a ⊗ₘ b) ≫ T')) :
    PreservesColimitsInEachVariable.{w} T := by
  have : Quasicategory B := ha.2.1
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
      (PresentableObj.preservesSmallColimits_comp ha.preservesSmallColimits (hT'.1 _)) this.symm
  · have e : lift (SSet.const x) (𝟙 M) ≫ (a ⊗ₘ b) ≫ T' =
        b ≫ lift (SSet.const (a.app _ x)) (𝟙 Y) ≫ T' := by
      rw [lift_map_assoc, ← Category.assoc b, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    have := h.comp_left (lift (SSet.const x) (𝟙 M))
    rw [e, ← Category.assoc] at this
    exact preservesSmallColimits_of_areNaturallyEquivalent hZ'
      (PresentableObj.preservesSmallColimits_comp hb.preservesSmallColimits (hT'.2 _)) this.symm

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- **A module is one in presentable infinity-categories exactly when its underlying
infinity-category is presentable and the action preserves small colimits in each variable.**  The
action is a functor `T` of an object of `V` and one of the module such that letting one point go to
the marked one is, up to natural equivalence, `T` at the image of the family in `V` and what is
left when the point is forgotten. -/
theorem isPresentableCommutativeModule_iff (h : IsCommutativeModule q s r)
    {P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q}
    (hP : P ≫ (underlying q).ι = (fibre s (NMarked.pt 1)).ι ≫ r) :
    IsPresentableCommutativeModule.{w} q s r ↔
      (∃ _ : Quasicategory (fibre s (NMarked.pt 0) : SSet.{u}),
        InfinityCat.IsPresentable.{w} (fibre s (NMarked.pt 0) : SSet.{u})) ∧
      ∀ (F D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0))
        (T : (underlying q : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) ⟶
          fibre s (NMarked.pt 0)),
        IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) F →
        IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
          MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D →
        AreNaturallyEquivalent D (lift P F ≫ T) → PreservesColimitsInEachVariable.{w} T := by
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
  have hM := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  have hQ : Quasicategory (tensoredUnderlying (associativeMonoidal q) r' : SSet.{u}) :=
    quasicategory_fibre _ _
  have hA : Quasicategory (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) := by
    have : InnerFibration (associativeMonoidal q) :=
      Straightening.innerFibration_of_isPullback sqq hc.1
    exact quasicategory_fibre _ _
  have hV : Quasicategory (underlying q : SSet.{u}) := by
    have := hc.1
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
  -- the two kinds of action functors correspond
  have key : ∀ {F' D' : (fibre (r' ≫ associativeMonoidal q) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) :
      SSet.{u}) ⟶ tensoredUnderlying (associativeMonoidal q) r'}
      {F D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
      {T' : (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) ⊗
        (tensoredUnderlying (associativeMonoidal q) r' : SSet.{u}) ⟶
          tensoredUnderlying (associativeMonoidal q) r'}
      {T : (underlying q : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) ⟶
        fibre s (NMarked.pt 0)},
      F' ≫ e₀.hom = e₁.hom ≫ F → D' ≫ e₀.hom = e₁.hom ≫ D →
      T' ≫ e₀.hom = (c.hom ⊗ₘ e₀.hom) ≫ T →
      (AreNaturallyEquivalent D' (lift (fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F' ≫ T') ↔
        AreNaturallyEquivalent D (lift P F ≫ T)) := by
    intro F' D' F D T' T hF hD hT
    have e : (lift (fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F' ≫ T') ≫ e₀.hom =
        e₁.hom ≫ lift P F ≫ T :=
      (Category.assoc _ _ _).trans ((congrArg (lift _ _ ≫ ·) hT).trans
        ((lift_map_assoc _ _ _ _ _).trans ((congrArg₂ (fun a b => lift a b ≫ T) hPe hF).trans
          (comp_lift_assoc _ _ _ _).symm)))
    constructor
    · intro hDT
      have := (hDT.comp_right e₀.hom).comp_left e₁.inv
      rwa [e, hD, Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at this
    · intro hDT
      have := (hDT.comp_left e₁.hom).comp_right e₀.inv
      rw [← e, ← hD] at this
      refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp this
      · exact (Category.assoc _ _ _).trans ((congrArg (D' ≫ ·) e₀.hom_inv_id).trans
          (Category.comp_id _))
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e₀.hom_inv_id).trans
          (Category.comp_id _))
  have cancel : ∀ {X Y Z Z' : SSet.{u}} (a : X ⟶ Y) (G : Y ⟶ Z) (e : Z' ≅ Z),
      (a ≫ G ≫ e.inv) ≫ e.hom = a ≫ G := fun _ _ _ => by simp
  have hi₀ : IsEquivalence e₀.hom := isEquivalence_of_isIso _
  have hi₀' : IsEquivalence e₀.inv := isEquivalence_of_isIso _
  constructor
  · rintro ⟨_, _, ⟨_, hp⟩, hT⟩
    refine ⟨⟨hM 0, hi₀.isPresentable_iff.1 hp⟩, fun F D T hF hD hDT => ?_⟩
    have lifted : ∀ {f : Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋1⦌) (NDelta.pt fun _ : Fin 1 => ⦋0⦌)}
        {φ : Edge (NMarked.pt.{u} (ι := Unit) 1) (NMarked.pt 0)},
        NMarked.cut.{u}.app _ f.edge = φ.edge → ∀ {G}, IsAssociatedFunctor s φ G →
        IsAssociatedFunctor (r' ≫ associativeMonoidal q) f (e₁.hom ≫ G ≫ e₀.inv) := by
      intro f φ hf G hG
      obtain ⟨e, e', he, he', hG'⟩ :=
        exists_isAssociatedFunctor_of_isPullback_named sq f φ hv₁ hv₀ hf hG
      obtain rfl : e = e₁ := Iso.ext ((cancel_mono (fibre s _).ι).1 (he.trans he₁.symm))
      obtain rfl : e' = e₀ := Iso.ext ((cancel_mono (fibre s _).ι).1 (he'.trans he₀.symm))
      exact hG'
    have hT' := hT ((c.hom ⊗ₘ e₀.hom) ≫ T ≫ e₀.inv) ⟨_, _,
      lifted OrderedMonoidModule.map_cut_edge_one hF,
      lifted OrderedMonoidModule.map_cut_edge_zero hD,
      (key (cancel _ _ e₀) (cancel _ _ e₀) (cancel _ _ e₀)).2 hDT⟩
    refine preservesColimitsInEachVariable_of_isEquivalence
      (fun K hK => hp.hasColimitsOfShape hK) hT' (a := c.inv)
      (@isEquivalence_of_isIso _ _ c.inv inferInstance hV) hi₀' hi₀' ?_
    exact (congrArg (AreNaturallyEquivalent _)
      ((tensorIso c e₀).inv_hom_id_assoc (T ≫ e₀.inv))).mpr (areNaturallyEquivalent_refl _)
  · rintro ⟨⟨_, hp⟩, hT⟩
    refine ⟨h, hl, ⟨hQ, hi₀.isPresentable_iff.2 hp⟩, ?_⟩
    rintro T' ⟨F', D', hF', hD', hDT'⟩
    have hF := exists_isAssociatedFunctor_app_of_isPullback sq hs _ _
      OrderedMonoidModule.map_cut_edge_one e₁ he₁ e₀ he₀ hv₁ hv₀ hF'
    have hD := exists_isAssociatedFunctor_app_of_isPullback sq hs _ _
      OrderedMonoidModule.map_cut_edge_zero e₁ he₁ e₀ he₀ hv₁ hv₀ hD'
    have hT₁ := hT _ _ ((c.inv ⊗ₘ e₀.inv) ≫ T' ≫ e₀.hom) hF hD
      ((key (e₁.hom_inv_id_assoc _).symm (e₁.hom_inv_id_assoc _).symm
        ((tensorIso c e₀).hom_inv_id_assoc (T' ≫ e₀.hom)).symm).1 hDT')
    refine preservesColimitsInEachVariable_of_isEquivalence
      (fun K hK => hp.hasColimitsOfShape hK) hT₁ (a := c.hom)
      (@isEquivalence_of_isIso _ _ c.hom inferInstance hA) hi₀ hi₀ ?_
    exact (congrArg (AreNaturallyEquivalent _)
      ((tensorIso c e₀).hom_inv_id_assoc (T' ≫ e₀.hom))).mpr (areNaturallyEquivalent_refl _)

end FurtherNotions
