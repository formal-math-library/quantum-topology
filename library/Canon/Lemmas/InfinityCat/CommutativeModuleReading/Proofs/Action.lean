import Canon.Bridge.Proofs.InfinityCat.Rigid.MonoidalSection.Operations
import Canon.Lemmas.FurtherNotions.SelfModule.ActionFunctors
import Canon.Lemmas.FurtherNotions.SelfModule.Pairs

/-!
# Several objects of an algebra act on an object of a module

Let `M` be a module in presentable infinity-categories over a presentably symmetric monoidal
infinity-category `V`.  A map from `{1, …, n}` to the empty set, with a base and a marked point,
lets the objects of `V` at the points that go to the marked one act on the object of `M`.  The
functor of these objects and of the object of `M` preserves small colimits in each variable: first
the objects of `V` are multiplied, then their product acts.

See more: Lurie, *Higher algebra*, Sections 4.5.1 and 4.8.1.

## Main results

* `InfinityCat.SymmetricMonoidalInfinityCategory.exists_product`: the multiplication of several
  objects of `V`.
* `InfinityCat.IsPresentableCommutativeModule.preservesColimitsInEachVariable`: the action of one
  object.
* `InfinityCat.IsPresentableCommutativeModule.exists_action`: the action of several objects.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  FurtherNotions

noncomputable section

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- Substitution of a functor of several variables for the first variable of a functor of two: if
both preserve small colimits in each variable, so does the result. -/
theorem PreservesColimitsSeparately.lift_option {κ : Type} [DecidableEq κ] {X : Option κ → SSet.{u}}
    {Y Z : SSet.{u}} {μ : piSSet (fun k => X (some k)) ⟶ Y}
    (hμ : PreservesColimitsSeparately.{w} μ) {T : Y ⊗ X none ⟶ Z}
    (hT : PreservesColimitsInEachVariable.{w} T) :
    PreservesColimitsSeparately.{w}
      (lift (piSSetLift (fun k => piSSetProj (some k)) ≫ μ) (piSSetProj none) ≫ T) := by
  have hs : Function.Injective (some : κ → Option κ) := Option.some_injective κ
  rintro (_ | k) x
  · rw [comp_lift_assoc, piSSetInsert_proj_self, ← Category.assoc,
      piSSetInsert_comp_reindex_of_ne some none Option.some_ne_none, SSet.const_comp]
    exact hT.2 _
  · have hk : (none : Option κ) ≠ some k := nofun
    have e : ∀ f : X (some k) ⟶ Y, lift f (SSet.const (x none hk)) =
        f ≫ lift (𝟙 Y) (SSet.const (x none hk)) := fun f => by
      rw [comp_lift, Category.comp_id, SSet.comp_const]
    rw [comp_lift_assoc, piSSetInsert_proj_of_ne _ _ hk, ← Category.assoc,
      piSSetInsert_comp_reindex some hs, e, Category.assoc]
    exact PresentableObj.preservesSmallColimits_comp (hμ _ _) (hT.1 _)

/-- In a presentably symmetric monoidal infinity-category a map from `{*, 1, …, n}` to `{*, 1}`
multiplies the objects at the points that it sends to `1`, by a functor that preserves small
colimits in each variable. -/
theorem SymmetricMonoidalInfinityCategory.exists_product {C : SymmetricMonoidalInfinityCategory.{u}}
    (hC : C.IsPresentablySymmetricMonoidal.{w}) {n : ℕ}
    {G : Fin n → ((fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1))}
    (hG : ∀ i, IsAssociatedFunctor C.proj (NFin.rho n i) (G i))
    {β : FinPtd.of.{u} n ⟶ FinPtd.of 1}
    {H : (fibre C.proj (NFin.pt n) : SSet.{u}) ⟶ fibre C.proj (NFin.pt 1)}
    (hH : IsAssociatedFunctor C.proj (nerve.edgeMk β) H)
    {κ : Type} [DecidableEq κ] {e : κ → Fin n} (he : Function.Injective e)
    (hβ : ∀ i, β i = some (0 : Fin 1) ↔ i ∈ Set.range e) :
    ∃ μ : piSSet (fun _ : κ => (underlying C.proj : SSet.{u})) ⟶ (underlying C.proj : SSet.{u}),
      PreservesColimitsSeparately.{w} μ ∧
        AreNaturallyEquivalent H (piSSetLift (fun k => G (e k)) ≫ μ) := by
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have : InnerFibration (Y := nerve FinPtd.{u}) C.proj := hc.1
  choose G' hG' hE using C.isSymmetricMonoidal.segal
  let U : SSet.{u} := underlying C.proj
  obtain ⟨f, hf, h₂⟩ : ∃ f : piSSet (fun _ : {i : Fin n // β i = some (0 : Fin 1)} => U) ⟶ U,
      PreservesColimitsSeparately.{w} f ∧ AreNaturallyEquivalent (H ≫ G' 1 0)
        (piSSetLift (G' n) ≫ (piSSetLift fun i => piSSetProj i.1) ≫ f) := by
    obtain ⟨o, ho, hmul, hnat⟩ := exists_isMultilinear_transport hG' hC
      (fun n => isEquivalence_piSSetLift_of_pi_lift (hE n)) β H hH
    subst ho
    exact ⟨CatFamily.operation o (0 : Fin 1), hmul (0 : Fin 1),
      hnat.comp_right (piSSetProj (0 : Fin 1))⟩
  have h₁ : AreNaturallyEquivalent (H ≫ G' 1 0) H := by
    refine IsAssociatedFunctor.areNaturallyEquivalent_comp hc (funext fun i => ?_) hH (hG' 1 0) hH
    change (β i).bind (FinPtd.rho 1 0) = β i
    rcases β i with _ | j
    · rfl
    · obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
  let σ : κ ≃ {i : Fin n // β i = some (0 : Fin 1)} :=
    Equiv.ofBijective (fun k => ⟨e k, (hβ _).2 ⟨k, rfl⟩⟩) ⟨fun a b h => he (congrArg Subtype.val h),
      fun i => ((hβ i.1).1 i.2).imp fun k hk => Subtype.ext hk⟩
  refine ⟨piSSetLift (fun i => piSSetProj (σ.symm i)) ≫ f, fun i x => ?_,
    h₁.symm.trans (h₂.trans ?_)⟩
  · obtain ⟨p, rfl⟩ := σ.symm.surjective i
    exact (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ f) (piSSetInsert_comp_reindex σ.symm σ.symm.injective p x)))).mpr (hf _ _)
  · have h : ∀ i : {i : Fin n // β i = some (0 : Fin 1)},
        AreNaturallyEquivalent (G' n i.1) (G (e (σ.symm i))) := fun i => by
      rw [show e (σ.symm i) = i.1 from congrArg Subtype.val (σ.apply_symm_apply i)]
      exact (hG' n i.1).areNaturallyEquivalent hc rfl (hG i.1)
    exact (AreNaturallyEquivalent.piSSet_lift h).comp_right f

/-- In a module in presentable infinity-categories letting one point go to the marked one preserves
small colimits in each variable, as a functor of the object of the algebra and of the object of the
module. -/
theorem IsPresentableCommutativeModule.preservesColimitsInEachVariable
    (hM : IsPresentableCommutativeModule.{w} q s r)
    {F D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
    (hF : IsAssociatedFunctor s (NMarked.forgetEdge Unit 1) F)
    (hD : IsAssociatedFunctor s (nerve.edgeMk (fun _ => MarkedPos.marked () :
      MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0)) D)
    {T : (underlying q : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
    (hT : AreNaturallyEquivalent D
      (lift (fibreMapOver NMarked.collapse r hM.1.comp_eq (NMarked.pt 1)) F ≫ T)) :
    PreservesColimitsInEachVariable.{w} T := by
  obtain ⟨h, hl, ⟨_, hpr⟩, hact⟩ := hM
  let r' := commutativeModuleRestrictionToMonoidal q s r h.comp_eq
  have hc := h.isSymmetricMonoidal.isCoCartesianFibration
  have hs := h.isCoCartesianFibration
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
  have := hs.1
  have := hc.1
  let P : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ underlying q :=
    fibreMapOver NMarked.collapse r h.comp_eq (NMarked.pt 1)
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
  obtain ⟨F', hF'⟩ := hl.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOf (SimplexCategory.δ (0 : Fin 2)))
  obtain ⟨D', hD'⟩ := hl.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOf (SimplexCategory.δ (1 : Fin 2)))
  have hFF : AreNaturallyEquivalent F (e₁.inv ≫ F' ≫ e₀.hom) := hF.areNaturallyEquivalent hs rfl
    (exists_isAssociatedFunctor_app_of_isPullback sq hs _ _
      OrderedMonoidModule.map_cut_edge_one e₁ he₁ e₀ he₀ hv₁ hv₀ hF')
  have hDD : AreNaturallyEquivalent D (e₁.inv ≫ D' ≫ e₀.hom) := hD.areNaturallyEquivalent hs rfl
    (exists_isAssociatedFunctor_app_of_isPullback sq hs _ _
      OrderedMonoidModule.map_cut_edge_zero e₁ he₁ e₀ he₀ hv₁ hv₀ hD')
  let T' := (associativeUnderlying q ⊗ₘ e₀.hom) ≫ T ≫ e₀.inv
  have key : AreNaturallyEquivalent D' (lift R F' ≫ T') := by
    have h₁ := ((hDD.symm.trans (hT.trans ((hFF.lift P).comp_right T))).comp_left e₁.hom).comp_right
      e₀.inv
    have e₂ : (e₁.hom ≫ e₁.inv ≫ D' ≫ e₀.hom) ≫ e₀.inv = D' := by
      rw [e₁.hom_inv_id_assoc, Category.assoc, e₀.hom_inv_id, Category.comp_id]
    have e₃ : (e₁.hom ≫ lift P (e₁.inv ≫ F' ≫ e₀.hom) ≫ T) ≫ e₀.inv = lift R F' ≫ T' := by
      rw [lift_map_assoc, hP, Category.assoc, Category.assoc, comp_lift_assoc, e₁.hom_inv_id_assoc]
    rwa [e₂, e₃] at h₁
  have hact' := hact T' ⟨F', D', hF', hD', key⟩
  refine preservesColimitsInEachVariable_of_isEquivalence
    (fun K hK => hasColimitsOfShape_of_isCocomplete hpr.1 hK) hact'
    (a := inv (associativeUnderlying q)) (isEquivalence_of_isIso _)
    (b := e₀.inv) (isEquivalence_of_isIso _) (c := e₀.inv) (isEquivalence_of_isIso _) ?_
  have e₄ : (inv (associativeUnderlying q) ⊗ₘ e₀.inv) ≫ T' = T ≫ e₀.inv := by
    rw [tensorHom_comp_tensorHom_assoc, IsIso.inv_hom_id, e₀.inv_hom_id, id_tensorHom_id,
      Category.id_comp]
  rw [e₄]
  exact areNaturallyEquivalent_refl _

/-- Several objects of the algebra act on an object of a presentable module by a functor that
preserves small colimits in each variable. -/
theorem IsPresentableCommutativeModule.exists_action (hq : IsSymmetricMonoidal q)
    (hV : (⟨V, q, hq⟩ : SymmetricMonoidalInfinityCategory.{u}).IsPresentablySymmetricMonoidal.{w})
    (hM : IsPresentableCommutativeModule.{w} q s r) {n : ℕ}
    {G : Fin n → ((fibre q (NFin.pt n) : SSet.{u}) ⟶ fibre q (NFin.pt 1))}
    (hG : ∀ i, IsAssociatedFunctor q (NFin.rho n i) (G i))
    {F₀ : (fibre s (NMarked.pt n) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
    (hF₀ : IsAssociatedFunctor s (NMarked.forgetEdge Unit n) F₀)
    (g : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0)
    {F : (fibre s (NMarked.pt n) : SSet.{u}) ⟶ fibre s (NMarked.pt 0)}
    (hF : IsAssociatedFunctor s (nerve.edgeMk g) F)
    {κ : Type} [DecidableEq κ] (e : κ → Fin n) (he : Function.Injective e)
    (hg : ∀ i, g i = MarkedPos.marked () ↔ i ∈ Set.range e) :
    ∃ μ : piSSet (fun o : Option κ =>
          o.elim (fibre s (NMarked.pt 0) : SSet.{u}) fun _ => (fibre q (NFin.pt 1) : SSet.{u})) ⟶
        (fibre s (NMarked.pt 0) : SSet.{u}),
      PreservesColimitsSeparately.{w} μ ∧
        AreNaturallyEquivalent F (piSSetLift (fun o => match o with
          | none => F₀
          | some k => fibreMapOver NMarked.collapse r hM.1.comp_eq (NMarked.pt n) ≫ G (e k)) ≫
            μ) := by
  have hc := hq.isCoCartesianFibration
  have hs := hM.1.isCoCartesianFibration
  have := hs.1
  -- first the objects of the algebra are multiplied, then their product acts
  let g₁ : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 1 := fun i =>
    if g i = MarkedPos.marked () then .elem (0 : Fin 1) else .base
  let a : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0 := fun _ => .marked ()
  have hga : g₁ ≫ a = g := funext fun i => by
    change (if g i = MarkedPos.marked () then MarkedPos.elem (0 : Fin 1) else
      MarkedPos.base).bind a = g i
    split_ifs with h
    · exact h.symm
    · rcases hi : g i with _ | _ | j
      · rfl
      · exact absurd hi h
      · exact j.elim0
  obtain ⟨F₁, hF₁⟩ : ∃ F₁ : (fibre s (NMarked.pt n) : SSet.{u}) ⟶ fibre s (NMarked.pt 1),
      IsAssociatedFunctor s (nerve.edgeMk g₁) F₁ := hs.exists_isAssociatedFunctor _
  obtain ⟨D, hD⟩ : ∃ D : (fibre s (NMarked.pt 1) : SSet.{u}) ⟶ fibre s (NMarked.pt 0),
      IsAssociatedFunctor s (nerve.edgeMk a) D := hs.exists_isAssociatedFunctor _
  obtain ⟨E, hE, -, -, S, hS, -⟩ := hM.1.segal 1
  let P (m : ℕ) : (fibre s (NMarked.pt m) : SSet.{u}) ⟶ fibre q (NFin.pt m) :=
    fibreMapOver NMarked.collapse r hM.1.comp_eq (NMarked.pt m)
  let T : (underlying q : SSet.{u}) ⊗ (fibre s (NMarked.pt 0) : SSet.{u}) ⟶
    fibre s (NMarked.pt 0) := S ≫ D
  have hT : AreNaturallyEquivalent D (lift (P 1) E ≫ T) := by
    have := hS.comp_right D
    rwa [Category.id_comp, Category.assoc] at this
  have hcol := hM.preservesColimitsInEachVariable hE hD hT
  obtain ⟨H, hH⟩ : ∃ H : (fibre q (NFin.pt n) : SSet.{u}) ⟶ fibre q (NFin.pt 1),
      IsAssociatedFunctor q (nerve.edgeMk (MarkedFin.collapse.map g₁)) H :=
    hc.exists_isAssociatedFunctor _
  have h₁ : AreNaturallyEquivalent (F₁ ≫ P 1) (P n ≫ H) := by
    refine areNaturallyEquivalent_comp_fibreMapOver hc NMarked.collapse r hM.1.comp_eq
      hM.1.isCoCartesianEdge_map hF₁ ?_
    obtain ⟨h, hh, h₀, h₁⟩ := hH
    have he : ((nerve.edgeMk g₁).map NMarked.collapse).edge =
        (nerve.edgeMk (MarkedFin.collapse.map g₁)).edge := nerveMap_app_mk₁ _ _
    exact ⟨h, he ▸ hh, h₀, h₁⟩
  obtain ⟨μ, hμ, hHμ⟩ := SymmetricMonoidalInfinityCategory.exists_product hV hG hH he fun i => by
    rw [← hg]
    change (g₁ i).elem? = _ ↔ _
    by_cases h : g i = MarkedPos.marked () <;> simp [g₁, h, MarkedPos.elem?]
  have h₂ : AreNaturallyEquivalent (F₁ ≫ E) F₀ := by
    refine IsAssociatedFunctor.areNaturallyEquivalent_comp hs (funext fun i => ?_) hF₁ hE hF₀
    change (if g i = MarkedPos.marked () then MarkedPos.elem (0 : Fin 1) else
      MarkedPos.base).bind (fun _ => MarkedPos.base) = MarkedPos.base
    split_ifs <;> rfl
  have h₃ : AreNaturallyEquivalent (F₁ ≫ D) F :=
    IsAssociatedFunctor.areNaturallyEquivalent_comp hs hga hF₁ hD hF
  refine ⟨_, hμ.lift_option
    (X := fun o => o.elim (fibre s (NMarked.pt 0) : SSet.{u}) fun _ => underlying q) hcol, ?_⟩
  have h₄ : AreNaturallyEquivalent (lift (F₁ ≫ P 1) (F₁ ≫ E))
      (lift (P n ≫ piSSetLift (fun k => G (e k)) ≫ μ) F₀) :=
    (h₁.trans (hHμ.comp_left (P n))).prod_lift h₂
  have h₅ := hT.comp_left F₁
  rw [comp_lift_assoc] at h₅
  exact h₃.symm.trans (h₅.trans (h₄.comp_right T))

end InfinityCat
