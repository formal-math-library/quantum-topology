import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.Transfer
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.TensorUnitTransport
import Canon.Lemmas.InfinityCat.UnitObjectExists
import Canon.Lemmas.InfinityCat.UnitObjectVertex
import Canon.Lemmas.FurtherNotions.SelfModule.ActionFunctors
import Canon.Lemmas.FurtherNotions.SelfModule.FunctorModule

/-!
# The action on the unit

A symmetric monoidal functor `f : V ⟶ C` makes `C` a module over `V`.  The objects `v` of `V` act
on the unit of `C` as `f v`, naturally in `v`, and so they do in every equivalent module.

See more: Lurie, *Higher algebra*, Section 4.8.4.

## Main results

* `FurtherNotions.exists_action_unit`
* `FurtherNotions.exists_isActionFunctor_unit`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {C : SymmetricMonoidalInfinityCategory.{u}} {f : V ⟶ C.total}
  {E : M ⟶ functorModule C.proj f}

/-- **The action on the unit.**  A module equivalent to that of a symmetric monoidal functor `f` has
an object on which the objects `v` act as `f v`. -/
theorem exists_action_unit (hm : IsCommutativeModule q s r) (hf : IsSymMonFunctor q C.proj f)
    (hE : IsEquivalenceOver s (functorModule.toBase C.proj f) E)
    (hr : E ≫ functorModule.toAlgebra C.proj f = r)
    {P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q}
    (hP : P ≫ (underlying q).ι = (fibre s (NMarked.pt 1)).ι ≫ r) :
    ∃ m : (fibre s (NMarked.pt 0) : SSet.{u}) _⦋0⦌,
      ∀ (F D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0))
        (T : (underlying q : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) ⟶
          fibre s (NMarked.pt 0)),
        IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) F →
        IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
          MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D →
        AreNaturallyEquivalent D (lift P F ≫ T) →
        AreNaturallyEquivalent
          (lift (𝟙 _) (SSet.const m) ≫ T ≫ fibreMap E hE.1 (NMarked.pt 0) ≫
            functorModuleFamily C.proj f 0)
          (fibreMap f hf.1 (NFin.pt 1)) := by
  have hp : E ≫ functorModule.toBase C.proj f = s := hE.1
  have hq := hm.isSymmetricMonoidal
  have hs := hm.isCoCartesianFibration
  have hC := C.isSymmetricMonoidal
  have hb := (isCommutativeModule_functorModule hq hC hf).isCoCartesianFibration
  have := hs.1
  have := hb.1
  have := hq.isCoCartesianFibration.1
  have := hC.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := fun m => quasicategory_fibre s (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre C.proj (NFin.pt m)
  have : Quasicategory (underlying q : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory M := quasicategory_of_innerFibration s
  have : Quasicategory (functorModule C.proj f) :=
    quasicategory_of_innerFibration (functorModule.toBase C.proj f)
  have hc : ∀ e, IsCoCartesianEdge s e →
      IsCoCartesianEdge (functorModule.toBase C.proj f) (E.app _ e) := fun e he => by
    have : InnerFibration (E ≫ functorModule.toBase C.proj f) := hp.symm ▸ hs.1
    exact (FoundationalLemmas.isCoCartesianEdge_app_iff hE.isEquivalence e).2 (hp.symm ▸ he)
  -- the families of the objects of `M`, with the action by the tensor product
  let Φ (n : ℕ) : (fibre s (NMarked.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt (n + 1)) :=
    fibreMap E hp (NMarked.pt n) ≫ functorModuleFamily C.proj f n
  have hΦ : ∀ {m n : ℕ} (φ : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of n)
      {F : (fibre s (NMarked.pt m) : SSet.{u}) ⟶ fibre s (NMarked.pt n)}
      (_ : IsAssociatedFunctor s (nerve.edgeMk φ) F)
      {G : (fibre C.proj (NFin.pt (m + 1)) : SSet.{u}) ⟶ fibre C.proj (NFin.pt (n + 1))}
      (_ : IsAssociatedFunctor C.proj (nerve.edgeMk (MarkedFin.withMarked.map φ)) G),
      AreNaturallyEquivalent (F ≫ Φ n) (Φ m ≫ G) := fun {m n} φ F hF G hG => by
    obtain ⟨F₀, hF₀⟩ := hb.exists_isAssociatedFunctor
      (nerve.edgeMk φ : Edge (NMarked.pt.{u} (ι := Unit) m) (NMarked.pt n))
    have h₁ := (hF.areNaturallyEquivalent_comp_fibreMap hb E hp hc hF₀).comp_right
      (functorModuleFamily C.proj f n)
    have h₂ := (areNaturallyEquivalent_functorModuleFamily hq hC hf φ hF₀ hG).comp_left
      (fibreMap E hp (NMarked.pt m))
    simp only [Φ, Category.assoc] at h₁ h₂ ⊢
    exact h₁.trans h₂
  have hE₀ : IsEquivalence (Φ 0) := (hE.isEquivalence_fibreMap _).comp
    (isEquivalence_functorModuleFamily_zero hq hC hf)
  obtain ⟨-, -, S, -, hS⟩ := id hE₀
  obtain ⟨F₁, hF₁, -, -, G, hG, hG'⟩ := hm.segal 1
  obtain rfl : P = fibreMapOver NMarked.collapse r hm.comp_eq (NMarked.pt 1) :=
    (cancel_mono (underlying q).ι).1 (hP.trans (Subcomplex.lift_ι _ _).symm)
  let P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q :=
    fibreMapOver NMarked.collapse r hm.comp_eq (NMarked.pt 1)
  -- an object `m` of the module that is the unit, and the pairs `(v, m)`
  obtain ⟨x, hx⟩ := C.exists_unit_object
  let m := S.app _ x
  let W : (underlying q : SSet.{u}) ⟶ fibre s (NMarked.pt 1) :=
    lift (𝟙 _) (SSet.const m) ≫ G
  have hW : AreNaturallyEquivalent (W ≫ lift P F₁) (lift (𝟙 _) (SSet.const m)) := by
    have := hG'.comp_left (lift (𝟙 (underlying q : SSet.{u})) (SSet.const m))
    rwa [Category.comp_id, ← Category.assoc] at this
  obtain ⟨A, hA⟩ := hC.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.fold.{u} 2)
  obtain ⟨G₀, hG₀⟩ := hC.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.rho.{u} 2 0)
  obtain ⟨G₁, hG₁⟩ := hC.isCoCartesianFibration.exists_isAssociatedFunctor (NFin.rho.{u} 2 1)
  have h₀ : AreNaturallyEquivalent ((W ≫ Φ 1) ≫ G₀) (fibreMap f hf.1 (NFin.pt 1)) := by
    have e : (MarkedPos.forgetKept 1 : FinPtd.of.{u} 2 ⟶ FinPtd.of 1) = FinPtd.rho 2 0 := by
      funext i
      fin_cases i <;> rfl
    have hcomp := (isCommutativeModule_functorModule hq hC hf).comp_eq
    have h := (areNaturallyEquivalent_functorModule_toAlgebra hC hf.1 1 hcomp
      (G := G₀) (e ▸ hG₀)).comp_left (W ≫ fibreMap E hp (NMarked.pt 1))
    have hP' : fibreMap E hp (NMarked.pt 1) ≫ fibreMapOver NMarked.collapse
        (functorModule.toAlgebra C.proj f) hcomp (NMarked.pt 1) = P := by
      refine (cancel_mono (underlying q).ι).1 ((Category.assoc _ _ _).trans ?_)
      refine (congrArg (fibreMap E hp _ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ functorModule.toAlgebra C.proj f)
        (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).trans ?_))
      exact (congrArg ((fibre s _).ι ≫ ·) hr).trans hP.symm
    have h' := hW.comp_right (fst _ _ ≫ fibreMap f hf.1 (NFin.pt 1))
    have h'' := congrArg (W ≫ · ≫ fibreMap f hf.1 (NFin.pt 1)) hP'
    simp only [Φ, Category.assoc, lift_fst_assoc, Category.id_comp] at h h' h'' ⊢
    exact h.symm.trans (h''.symm ▸ h')
  have h₁ : AreNaturallyEquivalent ((W ≫ Φ 1) ≫ G₁) (SSet.const x) := by
    have h := (hΦ _ hF₁ (G := G₁) (withMarked_map_forget.{u} 1 ▸ hG₁)).comp_left W
    have h' := hW.comp_right (snd _ _ ≫ Φ 0)
    have h'' := hS.comp_left (SSet.const (X := underlying q) x)
    rw [← Category.assoc, const_comp] at h''
    simp only [Category.assoc, lift_snd_assoc, Category.comp_id] at h' h'' ⊢
    exact h.symm.trans (h'.trans h'')
  refine ⟨m, fun F D T hF hD hDT => ?_⟩
  have h₂ : AreNaturallyEquivalent ((W ≫ Φ 1) ≫ A) (W ≫ D ≫ Φ 0) := by
    have h := (hΦ _ hD (G := A) (withMarked_map_act.{u} ▸ hA)).comp_left W
    simp only [Category.assoc] at h ⊢
    exact h.symm
  have h₃ : AreNaturallyEquivalent (W ≫ D) (lift (𝟙 _) (SSet.const m) ≫ T) := by
    have hFF := hF.areNaturallyEquivalent hs rfl hF₁
    have h := (hDT.trans ((hFF.lift P).comp_right T)).comp_left W
    rw [← Category.assoc] at h
    exact h.trans (hW.comp_right T)
  have h₄ := h₃.symm.comp_right (Φ 0)
  simp only [Category.assoc] at h₄
  exact h₄.trans (h₂.symm.trans
    (hC.areNaturallyEquivalent_fold_unit hA hG₀ hG₁ hx.isUnitVertex h₀ h₁))

/-- The same for an action functor of the left-tensored infinity-category below the module. -/
theorem exists_isActionFunctor_unit (hm : IsCommutativeModule q s r)
    (hf : IsSymMonFunctor q C.proj f) (hE : IsEquivalenceOver s (functorModule.toBase C.proj f) E)
    (hr : E ≫ functorModule.toAlgebra C.proj f = r)
    {r' : commutativeModuleRestriction s ⟶ pullback q (NDelta.cut.{u} 1)}
    (hr' : commutativeModuleRestrictionToMonoidal q s r hm.comp_eq = r')
    {T : (deltaUnderlying 1 (associativeMonoidal q) : SSet.{u}) ⊗
      (tensoredUnderlying (associativeMonoidal q) r' : SSet.{u}) ⟶
        tensoredUnderlying (associativeMonoidal q) r'}
    (hT : IsActionFunctor (associativeMonoidal q) r' T) :
    ∃ (m : (tensoredUnderlying (associativeMonoidal q) r' : SSet.{u}) _⦋0⦌)
        (Ψ : (tensoredUnderlying (associativeMonoidal q) r' : SSet.{u}) ⟶ underlying C.proj),
      IsEquivalence Ψ ∧ AreNaturallyEquivalent ((lift (𝟙 _) (SSet.const m) ≫ T) ≫ Ψ)
        (associativeUnderlying q ≫ fibreMap f hf.1 (NFin.pt 1)) := by
  subst hr'
  let r' := commutativeModuleRestrictionToMonoidal q s r hm.comp_eq
  have hs := hm.isCoCartesianFibration
  have sq : IsPullback (pullback.fst s NMarked.cut.{u}) (r' ≫ associativeMonoidal q) s
      NMarked.cut := by
    rw [show r' ≫ associativeMonoidal q = pullback.snd _ _ from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have hv₀ : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋0⦌) = NMarked.pt 0 :=
    ComposableArrows.ext₀ rfl
  have hv₁ : NMarked.cut.{u}.app _ (NDelta.pt fun _ : Fin 1 => ⦋1⦌) = NMarked.pt 1 :=
    ComposableArrows.ext₀ rfl
  obtain ⟨e₀, he₀⟩ := exists_fibre_iso_of_isPullback sq hv₀
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sq hv₁
  have := isIso_associativeUnderlying q
  let P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q :=
    fibreMapOver NMarked.collapse r hm.comp_eq (NMarked.pt 1)
  obtain ⟨F, D, hF, hD, hDT⟩ := hT
  obtain ⟨m, hm'⟩ := exists_action_unit hm hf hE hr (P := P) (Subcomplex.lift_ι _ _)
  have h := hm' _ _ ((inv (associativeUnderlying q) ⊗ₘ e₀.inv) ≫ T ≫ e₀.hom)
    (exists_isAssociatedFunctor_app_of_isPullback sq hs _ _
      OrderedMonoidModule.map_cut_edge_one e₁ he₁ e₀ he₀ hv₁ hv₀ hF)
    (exists_isAssociatedFunctor_app_of_isPullback sq hs _ _
      OrderedMonoidModule.map_cut_edge_zero e₁ he₁ e₀ he₀ hv₁ hv₀ hD) ?_
  · refine ⟨e₀.inv.app _ m, e₀.hom ≫ fibreMap E hE.1 (NMarked.pt 0) ≫
      functorModuleFamily C.proj f 0, ?_, ?_⟩
    · have := hs.1
      have := (isCommutativeModule_functorModule hm.isSymmetricMonoidal C.isSymmetricMonoidal
        hf).isCoCartesianFibration.1
      have h := ((hE.isEquivalence_fibreMap (NMarked.pt 0)).comp
        (isEquivalence_functorModuleFamily_zero hm.isSymmetricMonoidal C.isSymmetricMonoidal
          hf)).iso_comp_iso e₀ (Iso.refl _)
      simpa only [Iso.refl_hom, Category.comp_id] using h
    · have h' := h.comp_left (associativeUnderlying q)
      refine (congrArg (AreNaturallyEquivalent · _) ?_).mp h'
      have e : associativeUnderlying q ≫ lift (𝟙 _) (SSet.const m) ≫
          (inv (associativeUnderlying q) ⊗ₘ e₀.inv) =
            lift (𝟙 _) (SSet.const (e₀.inv.app _ m)) := by
        rw [lift_map, comp_lift, Category.id_comp, IsIso.hom_inv_id, const_comp, comp_const]
      simpa only [Category.assoc] using congrArg (· ≫ T ≫ e₀.hom ≫
        fibreMap E hE.1 (NMarked.pt 0) ≫ functorModuleFamily C.proj f 0) e
  · have h := (hDT.comp_right e₀.hom).comp_left e₁.inv
    refine (congrArg (AreNaturallyEquivalent _) ?_).mp h
    let R : (fibre (r' ≫ associativeMonoidal q) (NDelta.pt fun _ : Fin 1 => ⦋1⦌) : SSet.{u}) ⟶
        deltaUnderlying 1 (associativeMonoidal q) := fibreMap r' rfl _
    have hP : R ≫ associativeUnderlying q = e₁.hom ≫ P := by
      refine (cancel_mono (underlying q).ι).1 ?_
      refine (Category.assoc _ _ _).trans ((congrArg (R ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (e₁.hom ≫ ·)
        (Subcomplex.lift_ι _ _)).trans (((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ r) he₁))))).symm
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst q (NDelta.cut.{u} 1))
        (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).trans ?_))
      exact congrArg ((fibre _ _).ι ≫ ·) (pullback.lift_fst _ _ _)
    have e : lift P (e₁.inv ≫ F ≫ e₀.hom) ≫ (inv (associativeUnderlying q) ⊗ₘ e₀.inv) =
        e₁.inv ≫ lift R F := by
      rw [lift_map, comp_lift, (IsIso.comp_inv_eq _).2 (show P = (e₁.inv ≫ R) ≫ _ by
        rw [Category.assoc, hP, e₁.inv_hom_id_assoc])]
      refine congrArg (lift (e₁.inv ≫ R)) ((Category.assoc _ _ _).trans ?_)
      exact congrArg (e₁.inv ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (F ≫ ·)
        e₀.hom_inv_id).trans (Category.comp_id F)))
    exact (congrArg (e₁.inv ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ T ≫ e₀.hom) e.symm).trans (Category.assoc _ _ _)))

end FurtherNotions
