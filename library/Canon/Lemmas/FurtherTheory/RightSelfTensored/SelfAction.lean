import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula
import Canon.Lemmas.FurtherTheory.MonoidalFunctorModule.RightAction
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.ProductWithOrder

/-!
# The actions of a monoidal infinity-category on itself

A monoidal infinity-category is left tensored over itself, the action being its tensor product,
and right tensored over itself, the action `(a, m) ↦ m ⊗ a` being the tensor product with the
factors exchanged.  Right tensored means left tensored over the reverse.

See more: Lurie, *Higher algebra*, 4.2.1 and 4.2.2.

## Main results

* `FurtherTheory.SelfAction.exists_action`
* `FurtherTheory.SelfAction.isLeftTensored_rightSelfTensored`,
  `FurtherTheory.SelfAction.exists_right_action`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet InfinityCat

noncomputable section

namespace FurtherTheory.SelfAction

section Iso

variable {A M M' : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : M' ⟶ A}

/-- An isomorphism over `A` as a pullback square over the base. -/
theorem isPullback_of_iso (e : M' ≅ M) (he : e.hom ≫ r = r') :
    IsPullback e.hom (r' ≫ p) (r ≫ p) (𝟙 _) :=
  IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, ← he, Category.assoc]⟩

/-- An action functor, seen through an isomorphism of left-tensored infinity-categories. -/
theorem isActionFunctor_of_iso (e : M' ≅ M) (he : e.hom ≫ r = r')
    {b : (tensoredUnderlying p r' : SSet.{u}) ≅ (tensoredUnderlying p r : SSet.{u})}
    (hb : b.hom ≫ (tensoredUnderlying p r).ι = (tensoredUnderlying p r').ι ≫ e.hom)
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r' : SSet.{u}) ⟶
      (tensoredUnderlying p r' : SSet.{u})} (hT : IsActionFunctor p r' T) :
    IsActionFunctor p r ((𝟙 _ ⊗ₘ b.inv) ≫ T ≫ b.hom) := by
  obtain ⟨F, D, hF, hD, h⟩ := hT
  have sq := isPullback_of_iso (p := p) e he
  have sq' := isPullback_of_iso (p := p) e.symm (r := r') (r' := r) (by
    rw [Iso.symm_hom, ← he, Iso.inv_hom_id_assoc])
  obtain ⟨a, ha⟩ := exists_fibre_iso_of_isPullback sq
    (s := NDelta.pt fun _ : Fin 1 => ⦋1⦌) (v := NDelta.pt fun _ : Fin 1 => ⦋1⦌) rfl
  have inv : ∀ {S : M'.Subcomplex} {S' : M.Subcomplex} (t : (S : SSet.{u}) ≅ (S' : SSet.{u})),
      t.hom ≫ S'.ι = S.ι ≫ e.hom → t.symm.hom ≫ S.ι = S'.ι ≫ e.symm.hom := fun t ht => by
    rw [Iso.symm_hom, Iso.inv_comp_eq, Iso.symm_hom, ← Category.assoc, ht, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  refine ⟨a.inv ≫ F ≫ b.hom, a.inv ≫ D ≫ b.hom,
    IsAssociatedFunctor.of_isPullback_named sq' _ _ rfl rfl rfl (inv a ha) (inv b hb) hF,
    IsAssociatedFunctor.of_isPullback_named sq' _ _ rfl rfl rfl (inv a ha) (inv b hb) hD, ?_⟩
  have key : lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) (a.inv ≫ F ≫ b.hom) ≫
      (𝟙 _ ⊗ₘ b.inv) = a.inv ≫ lift (fibreMap r' rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F := by
    ext1
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.comp_id, Category.assoc, lift_fst,
        Iso.eq_inv_comp, ← cancel_mono (fibre p _).ι, Category.assoc]
      simp only [fibreMap, Subcomplex.lift_ι]
      rw [reassoc_of% ha, he]
    · simp
  have h' := (h.comp_left a.inv).comp_right b.hom
  refine (congrArg₂ AreNaturallyEquivalent (Category.assoc _ _ _) ?_).mp h'
  refine Eq.trans ?_ (Category.assoc _ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ T ≫ b.hom) key).symm
  exact (congrArg (a.inv ≫ ·) (Category.assoc _ _ _)).trans (Category.assoc _ _ _).symm

end Iso

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}

/-- The identity is a monoidal functor. -/
theorem isMonoidalFunctor_id (p : C ⟶ NDelta.{u} 1) : IsMonoidalFunctor p p (𝟙 C) :=
  ⟨Category.id_comp _, fun _ he => he⟩

/-- The action on itself from the left as the one through the identity. -/
theorem inv_snd_comp_toAlgebra (p : C ⟶ NDelta.{u} 1) :
    (asIso (pullback.snd (𝟙 C) (selfTensored.toOperad p))).inv ≫
      leftModuleOfFunctor.toAlgebra p (𝟙 C) = selfTensored.toOperad p := by
  rw [Iso.inv_comp_eq, asIso_hom, ← pullback.condition, Category.comp_id]
  rfl

/-- **The action on itself from the left is the tensor product.**  The marked source identifies
the objects over the empty family with the underlying infinity-category. -/
theorem exists_action (hp : IsDeltaMonoidal 1 p) :
    ∃ S : (tensoredUnderlying p (selfTensored.toOperad p) : SSet.{u}) ⟶ deltaUnderlying 1 p,
      S ≫ (deltaUnderlying 1 p).ι =
          (tensoredUnderlying p (selfTensored.toOperad p)).ι ≫ selfTensored.source p ∧
        InfinityCat.IsEquivalence S ∧
        ∀ T P, IsActionFunctor p (selfTensored.toOperad p) T → IsMonoidalProduct p P →
          AreNaturallyEquivalent (T ≫ S) ((𝟙 _ ⊗ₘ S) ≫ P) := by
  have hf := isMonoidalFunctor_id p
  let e := (asIso (pullback.snd (𝟙 C) (selfTensored.toOperad p))).symm
  have he : e.hom ≫ leftModuleOfFunctor.toAlgebra p (𝟙 C) = selfTensored.toOperad p :=
    inv_snd_comp_toAlgebra p
  obtain ⟨b, hb⟩ := exists_fibre_iso_of_isPullback (isPullback_of_iso (p := p) e he)
    (s := NDelta.pt fun _ : Fin 1 => ⦋0⦌) (v := NDelta.pt fun _ : Fin 1 => ⦋0⦌) rfl
  have hS := ModuleAlong.isEquivalence_fibreSource_zero hp hp hf.1
  have := hp.isCoCartesianFibration.1
  have := (LeftTensored.isLeftTensored_selfTensored hp).isCoCartesianFibration.1
  have : Quasicategory (fibre (selfTensored.toOperad p ≫ p) (NDelta.pt fun _ : Fin 1 => ⦋0⦌) :
    SSet.{u}) := InfinityCat.quasicategory_fibre _ _
  obtain ⟨_, _, -⟩ := id hS
  refine ⟨b.hom ≫ ModuleAlong.fibreSource hf.1 0, ?_, (isEquivalence_of_isIso b.hom).comp hS,
    fun T P hT hP => ?_⟩
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (b.hom ≫ ·) (ModuleAlong.fibreSource_ι hf.1 0)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ leftModuleOfFunctor.source p (𝟙 C)) hb).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (Subcomplex.ι _ ≫ ·) ?_)
    exact (asIso (pullback.snd (𝟙 C) (selfTensored.toOperad p))).inv_hom_id_assoc _
  · have h := (ModuleAlong.areNaturallyEquivalent_action hp hf
      (isActionFunctor_of_iso (p := p) e he hb hT) hP).comp_left (𝟙 _ ⊗ₘ b.hom)
    have hid : fibreMap (𝟙 C) hf.1 (NDelta.corolla.{u} 1) = 𝟙 _ := by
      rw [← cancel_mono (fibre p _).ι, fibreMap, Subcomplex.lift_ι, Category.comp_id,
        Category.id_comp]
    rw [hid] at h
    have h₁ : (𝟙 (deltaUnderlying 1 p : SSet.{u}) ⊗ₘ b.hom) ≫ (𝟙 _ ⊗ₘ b.inv) = 𝟙 _ := by
      ext1 <;> simp
    have h₂ : (𝟙 (deltaUnderlying 1 p : SSet.{u}) ⊗ₘ b.hom) ≫
        (𝟙 _ ⊗ₘ ModuleAlong.fibreSource hf.1 0) =
          𝟙 _ ⊗ₘ (b.hom ≫ ModuleAlong.fibreSource hf.1 0) := by
      ext1 <;> simp
    refine (congrArg₂ AreNaturallyEquivalent ?_ ?_).mp h
    · have h₃ := congrArg (· ≫ T ≫ b.hom ≫ ModuleAlong.fibreSource hf.1 0) h₁
      refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans (h₃.trans (Category.id_comp _)))
      exact congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ P) h₂)

/-- The left action for a subcomplex of edges that is equal to it. -/
theorem isLeftTensored_of_eq {S : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex}
    (hS : S = selfTensored p) (hp : IsDeltaMonoidal 1 p) :
    IsLeftTensored p (S.ι ≫ arrowEnd C 1) := by
  subst hS
  exact LeftTensored.isLeftTensored_selfTensored hp

/-- **A monoidal infinity-category is right tensored over itself**: left tensored over its
reverse. -/
theorem isLeftTensored_rightSelfTensored (hp : IsDeltaMonoidal 1 p) :
    IsLeftTensored (reversedMonoidal p) (rightSelfTensored.toOperad p) :=
  isLeftTensored_of_eq (ModuleReversal.rightSelfTensored_eq_selfTensored p) hp.reversedMonoidal

/-- The action of the reverse from the left is `(a, m) ↦ m ⊗ a`. -/
theorem exists_reversed_action (hp : IsDeltaMonoidal 1 p) :
    ∃ (E : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ⟶ deltaUnderlying 1 p)
      (R : (tensoredUnderlying (reversedMonoidal p) (selfTensored.toOperad (reversedMonoidal p)) :
        SSet.{u}) ⟶ deltaUnderlying 1 p),
      E ≫ (deltaUnderlying 1 p).ι = (deltaUnderlying 1 (reversedMonoidal p)).ι ∧
        R ≫ (deltaUnderlying 1 p).ι = (tensoredUnderlying (reversedMonoidal p)
          (selfTensored.toOperad (reversedMonoidal p))).ι ≫
            selfTensored.source (reversedMonoidal p) ∧
        InfinityCat.IsEquivalence R ∧
        ∀ T P, IsActionFunctor (reversedMonoidal p) (selfTensored.toOperad (reversedMonoidal p)) T →
          IsMonoidalProduct p P →
            AreNaturallyEquivalent (T ≫ R) (lift (snd _ _ ≫ R) (fst _ _ ≫ E) ≫ P) := by
  obtain ⟨S, hS, hE, h⟩ := exists_action hp.reversedMonoidal
  obtain ⟨e, he⟩ : ∃ e : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ≅
      (deltaUnderlying 1 p : SSet.{u}), e.hom ≫ (deltaUnderlying 1 p).ι =
        (deltaUnderlying 1 (reversedMonoidal p)).ι ≫ 𝟙 C :=
    exists_fibre_iso_of_isPullback (isPullback_reversedMonoidal p)
      (NDelta.reverse_app_pt fun _ => ⦋1⦌)
  rw [Category.comp_id] at he
  obtain ⟨_, _, -⟩ := id hE
  have := quasicategory_of_iso e
  refine ⟨e.hom, S ≫ e.hom, he, by rw [Category.assoc, he, hS],
    hE.comp (isEquivalence_of_isIso e.hom), fun T P hT hP => ?_⟩
  obtain ⟨e', he', hP'⟩ := hP.exists_reversedMonoidal
  obtain rfl : e = e' := Iso.ext ((cancel_mono (deltaUnderlying 1 p).ι).1 (he.trans he'.symm))
  have h' := (h T _ hT hP').comp_right e.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at h'
  have key : lift (snd _ _ ≫ S ≫ e.hom) (fst _ _ ≫ e.hom) =
      (𝟙 _ ⊗ₘ S) ≫ (β_ _ _).hom ≫ (e.hom ⊗ₘ e.hom) := by
    ext1 <;> simp
  rw [key]
  simpa only [Category.assoc] using h'

/-- The formula for the action, for a subcomplex of edges that is equal to the action of the
reverse from the left. -/
theorem exists_right_action_of_eq {S : ((ihom (Δ[1] : SSet.{u})).obj C).Subcomplex}
    (hS : S = selfTensored (reversedMonoidal p)) (hp : IsDeltaMonoidal 1 p) :
    ∃ (E : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ⟶ deltaUnderlying 1 p)
      (R : (tensoredUnderlying (reversedMonoidal p) (S.ι ≫ arrowEnd C 1) : SSet.{u}) ⟶
        deltaUnderlying 1 p),
      E ≫ (deltaUnderlying 1 p).ι = (deltaUnderlying 1 (reversedMonoidal p)).ι ∧
        R ≫ (deltaUnderlying 1 p).ι =
          (tensoredUnderlying (reversedMonoidal p) (S.ι ≫ arrowEnd C 1)).ι ≫
            S.ι ≫ arrowEnd C 0 ∧
        InfinityCat.IsEquivalence R ∧
        ∀ T P, IsActionFunctor (reversedMonoidal p) (S.ι ≫ arrowEnd C 1) T →
          IsMonoidalProduct p P →
            AreNaturallyEquivalent (T ≫ R) (lift (snd _ _ ≫ R) (fst _ _ ≫ E) ≫ P) := by
  subst hS
  exact exists_reversed_action hp

/-- **The action on itself from the right is `(a, m) ↦ m ⊗ a`.**  The marked source identifies the
objects over the empty family with the underlying infinity-category. -/
theorem exists_right_action (hp : IsDeltaMonoidal 1 p) :
    ∃ (E : (deltaUnderlying 1 (reversedMonoidal p) : SSet.{u}) ⟶ deltaUnderlying 1 p)
      (R : (tensoredUnderlying (reversedMonoidal p) (rightSelfTensored.toOperad p) : SSet.{u}) ⟶
        deltaUnderlying 1 p),
      E ≫ (deltaUnderlying 1 p).ι = (deltaUnderlying 1 (reversedMonoidal p)).ι ∧
        R ≫ (deltaUnderlying 1 p).ι =
          (tensoredUnderlying (reversedMonoidal p) (rightSelfTensored.toOperad p)).ι ≫
            rightSelfTensored.source p ∧
        InfinityCat.IsEquivalence R ∧
        ∀ T P, IsActionFunctor (reversedMonoidal p) (rightSelfTensored.toOperad p) T →
          IsMonoidalProduct p P →
            AreNaturallyEquivalent (T ≫ R) (lift (snd _ _ ≫ R) (fst _ _ ≫ E) ≫ P) :=
  exists_right_action_of_eq (ModuleReversal.rightSelfTensored_eq_selfTensored p) hp

end FurtherTheory.SelfAction
