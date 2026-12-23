import Canon.Lemmas.FurtherTheory.ProductTensor.RightZeroSection
import Canon.Lemmas.FurtherTheory.ProductTensor.SplitTensor
import Canon.Lemmas.FurtherTheory.ProductTensor.TwoFactors

/-!
# Products of right actions

The product `M₀ × M₁` of two infinity-categories with actions of `A` from the right is the fibre
product over `A`.  The projections and, by the zero sections, the inclusions of the factors are
linear and preserve colimits, and each underlying object is the sum of its two pieces.

## Main results

* `FurtherTheory.isEquivalence_barEnds_of_right`: the underlying infinity-category.
* `FurtherTheory.isLinearFunctor_fst_snd`, `FurtherTheory.isLinearFunctor_incl`
* `FurtherTheory.isAdditive_fibre_splitting`: objects are sums of their pieces.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

variable {A M₀ M₁ N T₀ T₁ : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r₀ : M₀ ⟶ A} {r₁ : M₁ ⟶ A}
  {l : N ⟶ A}

/-- The underlying infinity-category of a product of right actions is the product of the two
underlying ones. -/
theorem isEquivalence_barEnds_of_right (h₀ : IsLeftTensored (reversedMonoidal p) r₀)
    (h₁ : IsLeftTensored (reversedMonoidal p) r₁) :
    InfinityCat.IsEquivalence (barEnds p r₀ r₁) := by
  obtain ⟨e, -, he, -, -⟩ := RightTensored.exists_fibre_iso p (pullback.fst r₀ r₁ ≫ r₀) 0
  obtain ⟨e₀, -, he₀, -, -⟩ := RightTensored.exists_fibre_iso p r₀ 0
  obtain ⟨e₁, -, he₁, -, -⟩ := RightTensored.exists_fibre_iso p r₁ 0
  have h := (isEquivalence_barEnds_of_isLeftTensored h₀.isCoCartesianFibration h₁).iso_comp_iso e
    (e₀.symm ⊗ᵢ e₁.symm)
  have he₀' : e₀.inv ≫ (tensoredUnderlying p r₀).ι = (tensoredUnderlying _ r₀).ι := by
    rw [Iso.inv_comp_eq, he₀]
  have he₁' : e₁.inv ≫ (tensoredUnderlying p r₁).ι = (tensoredUnderlying _ r₁).ι := by
    rw [Iso.inv_comp_eq, he₁]
  have key : barEnds p r₀ r₁ = e.hom ≫ barEnds (reversedMonoidal p) r₀ r₁ ≫
      (e₀.symm ⊗ᵢ e₁.symm).hom := by
    refine CartesianMonoidalCategory.hom_ext _ _ ((cancel_mono (tensoredUnderlying p r₀).ι).1 ?_)
      ((cancel_mono (tensoredUnderlying p r₁).ι).1 ?_)
    · exact (congrArg (· ≫ pullback.fst r₀ r₁) he).symm.trans (congrArg (fun φ => e.hom ≫
        fibreMap (p := barToBase (reversedMonoidal p) r₀ r₁) (pullback.fst r₀ r₁) rfl _ ≫ φ)
          he₀').symm
    · exact (congrArg (· ≫ pullback.snd r₀ r₁) he).symm.trans (congrArg (fun φ => e.hom ≫
        fibreMap (p := barToBase (reversedMonoidal p) r₀ r₁) (pullback.snd r₀ r₁)
          (StableRelativeTensor.snd_comp_eq_barToBase _ _ _) _ ≫ φ) he₁').symm
  exact key.symm ▸ h

/-- The underlying infinity-category of a presentable right action is presentable. -/
theorem exists_isPresentable_of_right {M : SSet.{u}} {r : M ⟶ A}
    (h : IsPresentablyLeftTensored.{w} (reversedMonoidal p) r) :
    ∃ _ : Quasicategory (tensoredUnderlying p r : SSet.{u}),
      InfinityCat.IsPresentable.{w} (tensoredUnderlying p r : SSet.{u}) := by
  obtain ⟨-, ⟨_, hP⟩, -⟩ := h
  obtain ⟨e, -⟩ := RightTensored.exists_fibre_iso p r 0
  have := quasicategory_of_iso e.symm
  exact ⟨this, (isEquivalence_of_isIso e.hom).isPresentable_iff.2 hP⟩

/-- The product of two right actions is a coCartesian fibration over `N(Δᵒᵖ)`, and its projections
are linear. -/
theorem isLinearFunctor_fst_snd (hp : IsCoCartesianFibration p)
    (h₀ : IsLeftTensored (reversedMonoidal p) r₀) (h₁ : IsLeftTensored (reversedMonoidal p) r₁) :
    IsCoCartesianFibration ((pullback.fst r₀ r₁ ≫ r₀) ≫ p) ∧
      IsLinearFunctor p (pullback.fst r₀ r₁ ≫ r₀) r₀ (pullback.fst r₀ r₁) ∧
        IsLinearFunctor p (pullback.fst r₀ r₁ ≫ r₀) r₁ (pullback.snd r₀ r₁) := by
  have h := StableRelativeTensor.isCoCartesianFibration_and_components hp
    (RightTensored.isCoCartesianFibration h₀) (RightTensored.isCoCartesianFibration h₁)
    (RightTensored.isCoCartesianEdge_map h₀) (RightTensored.isCoCartesianEdge_map h₁)
    h₁.isIsofibration
  exact ⟨h.1, ⟨rfl, fun e he => (h.2 e he).1⟩,
    ⟨pullback.condition.symm, fun e he => (h.2 e he).2⟩⟩

/-- The inclusion of a factor of a product of right actions, at the zero section of the other, is
linear. -/
theorem isLinearFunctor_incl {M : SSet.{u}} {π₀ : M ⟶ M₀} {π₁ : M ⟶ M₁}
    (sq : IsPullback π₀ π₁ r₀ r₁) (hp : InnerFibration p)
    (h₀ : IsLeftTensored (reversedMonoidal p) r₀) (h₁ : IsLeftTensored (reversedMonoidal p) r₁)
    {σ : LowerSection r₁}
    (hσ : ∀ e, IsCoCartesianEdge p e → IsCoCartesianEdge (r₁ ≫ p) (σ.sec.app _ e)) :
    IsLinearFunctor p r₀ (π₀ ≫ r₀) (σ.incl sq) := by
  have := h₁.innerFibration
  refine ⟨by rw [← Category.assoc, σ.incl_comp, Category.id_comp], fun e he => ?_⟩
  refine isCoCartesianEdge_fibreProduct sq.flip (qX := r₀ ≫ p) (qY := r₁ ≫ p) rfl hp
    (RightTensored.isCoCartesianEdge_map h₁) ?_ ?_
  · rw [← NatTrans.comp_app_apply, σ.incl_comp', NatTrans.comp_app_apply]
    exact hσ _ (RightTensored.isCoCartesianEdge_map h₀ e he)
  · rw [← NatTrans.comp_app_apply, σ.incl_comp]
    exact he

variable (h₀ : IsPresentablyLeftTensored.{w} (reversedMonoidal p) r₀)
  (h₁ : IsPresentablyLeftTensored.{w} (reversedMonoidal p) r₁)

include h₀ h₁

/-- The projections of a product of right actions preserve colimits. -/
theorem preservesSmallColimits_underlying_fst_snd
    (hf : IsLinearFunctor p (pullback.fst r₀ r₁ ≫ r₀) r₀ (pullback.fst r₀ r₁))
    (hs : IsLinearFunctor p (pullback.fst r₀ r₁ ≫ r₀) r₁ (pullback.snd r₀ r₁)) :
    SSet.PreservesSmallColimits.{w} hf.underlying ∧
      SSet.PreservesSmallColimits.{w} hs.underlying := by
  obtain ⟨_, hM₀⟩ := exists_isPresentable_of_right h₀
  obtain ⟨_, hM₁⟩ := exists_isPresentable_of_right h₁
  have h := isEquivalence_barEnds_of_right h₀.1 h₁.1
  have := h.1
  have := h.2.1
  have hc := preservesSmallColimits_fst_snd.{w} (fun _ hK => hM₀.hasColimitsOfShape hK)
    (fun _ hK => hM₁.hasColimitsOfShape hK)
  have e₀ : barEnds p r₀ r₁ ≫ fst _ _ = hf.underlying := lift_fst _ _
  have e₁ : barEnds p r₀ r₁ ≫ snd _ _ = hs.underlying := lift_snd _ _
  rw [← e₀, ← e₁]
  have hm : SSet.PreservesSmallColimits.{w} (barEnds p r₀ r₁) :=
    (preservesSmallColimits_iff _).2 fun _ _ _ _ ha => (h.isColimitCocone_comp_iff ha.1).2 ha
  exact ⟨PresentableObj.preservesSmallColimits_comp hm hc.1,
    PresentableObj.preservesSmallColimits_comp hm hc.2⟩

/-- The inclusion of the first factor, at the zero section of the second, preserves colimits. -/
theorem preservesSmallColimits_underlying_incl_fst {σ : LowerSection r₁}
    (hσ : ∀ a, HasInitialEntries p r₁ (σ.sec.app _ a))
    (hi : IsLinearFunctor p r₀ (pullback.fst r₀ r₁ ≫ r₀)
      (σ.incl (IsPullback.of_hasPullback r₀ r₁))) :
    SSet.PreservesSmallColimits.{w} hi.underlying := by
  obtain ⟨_, -⟩ := exists_isPresentable_of_right h₀
  obtain ⟨_, -⟩ := exists_isPresentable_of_right h₁
  have := h₁.1.isIsofibration.1
  refine preservesSmallColimits_of_lift (isEquivalence_barEnds_of_right h₀.1 h₁.1) ?_
    (preservesSmallColimits_of_isHomInitial fun x => (hσ _).isHomInitial
      (RightTensored.isCoCartesianFibration h₁.1).1 (congrArg (fun φ : M₀ ⟶ M₁ =>
        φ.app (op ⦋0⦌) x.1) (σ.incl_comp' (IsPullback.of_hasPullback r₀ r₁))))
  refine (congrArg SSet.PreservesSmallColimits.{w} ((cancel_mono (tensoredUnderlying p r₀).ι).1
    (congrArg ((tensoredUnderlying p r₀).ι ≫ ·) (σ.incl_comp (IsPullback.of_hasPullback r₀ r₁))) :
      _ = 𝟙 _)).mpr fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso _ hc

/-- The inclusion of the second factor, at the zero section of the first, preserves colimits. -/
theorem preservesSmallColimits_underlying_incl_snd {σ : LowerSection r₀}
    (hσ : ∀ a, HasInitialEntries p r₀ (σ.sec.app _ a))
    (hi : IsLinearFunctor p r₁ (pullback.fst r₀ r₁ ≫ r₀)
      (σ.incl (IsPullback.of_hasPullback r₀ r₁).flip)) :
    SSet.PreservesSmallColimits.{w} hi.underlying := by
  obtain ⟨_, -⟩ := exists_isPresentable_of_right h₀
  obtain ⟨_, -⟩ := exists_isPresentable_of_right h₁
  have := h₀.1.isIsofibration.1
  refine preservesSmallColimits_of_lift (isEquivalence_barEnds_of_right h₀.1 h₁.1)
    (preservesSmallColimits_of_isHomInitial fun x => (hσ _).isHomInitial
      (RightTensored.isCoCartesianFibration h₀.1).1 (congrArg (fun φ : M₁ ⟶ M₀ =>
        φ.app (op ⦋0⦌) x.1) (σ.incl_comp' (IsPullback.of_hasPullback r₀ r₁).flip))) ?_
  refine (congrArg SSet.PreservesSmallColimits.{w} ((cancel_mono (tensoredUnderlying p r₁).ι).1
    (congrArg ((tensoredUnderlying p r₁).ι ≫ ·)
      (σ.incl_comp (IsPullback.of_hasPullback r₀ r₁).flip)) : _ = 𝟙 _)).mpr
        fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso _ hc

/-- **Each underlying object of a product of right actions is the sum of its pieces.** -/
theorem isAdditive_fibre_splitting {σ₀ : LowerSection r₀} {σ₁ : LowerSection r₁}
    (hσ₀ : ∀ a, HasInitialEntries p r₀ (σ₀.sec.app _ a))
    (hσ₁ : ∀ a, HasInitialEntries p r₁ (σ₁.sec.app _ a))
    {q : ∀ j, pieces M₀ M₁ j ⟶ NDelta.{u} 1}
    (hproj : ∀ j, (σ₀.splitting σ₁ (IsPullback.of_hasPullback r₀ r₁)).proj j ≫ q j =
      (pullback.fst r₀ r₁ ≫ r₀) ≫ p)
    (hincl : ∀ j, (σ₀.splitting σ₁ (IsPullback.of_hasPullback r₀ r₁)).incl j ≫
      (pullback.fst r₀ r₁ ≫ r₀) ≫ p = q j)
    (hcyl : ∀ j, (σ₀.splitting σ₁ (IsPullback.of_hasPullback r₀ r₁)).cyl j ≫
      (pullback.fst r₀ r₁ ≫ r₀) ≫ p = fst _ _ ≫ (pullback.fst r₀ r₁ ≫ r₀) ≫ p) :
    ((σ₀.splitting σ₁ (IsPullback.of_hasPullback r₀ r₁)).fibre hproj hincl hcyl
      (NDelta.pt fun _ => ⦋0⦌)).IsAdditive (𝟙 _) := by
  obtain ⟨_, hM₀⟩ := exists_isPresentable_of_right h₀
  obtain ⟨_, hM₁⟩ := exists_isPresentable_of_right h₁
  have := h₀.1.isIsofibration.1
  have := h₁.1.isIsofibration.1
  have hJ : ∀ n, Small.{w} ((DiscreteDiagram.sset (ULift.{u} Bool)).obj n) := fun _ =>
    inferInstanceAs (Small.{w} (ULift.{u} Bool))
  refine Splitting.isAdditive_id_of_lift (isEquivalence_barEnds_of_right h₀.1 h₁.1) ?_ ?_
  · refine Splitting.isAdditive_of_piece (hM₀.hasColimitsOfShape hJ)
      (i := ⟨false⟩) ((cancel_mono (tensoredUnderlying p r₀).ι).1
        (congrArg ((fibre _ _).ι ▷ Δ[1] ≫ ·)
          (σ₁.fill_comp (IsPullback.of_hasPullback r₀ r₁)))) ?_
    rintro ⟨_ | _⟩ hj x
    · exact absurd rfl hj
    · exact (hσ₀ _).isHomInitial (RightTensored.isCoCartesianFibration h₀.1).1
        (congrArg (fun φ : M₁ ⟶ M₀ => φ.app (op ⦋0⦌) ((pullback.snd r₀ r₁).app _ x.1))
          (σ₀.incl_comp' (IsPullback.of_hasPullback r₀ r₁).flip))
  · refine Splitting.isAdditive_of_piece (hM₁.hasColimitsOfShape hJ)
      (i := ⟨true⟩) ((cancel_mono (tensoredUnderlying p r₁).ι).1
        (congrArg ((fibre _ _).ι ▷ Δ[1] ≫ ·)
          (σ₀.fill_comp (IsPullback.of_hasPullback r₀ r₁).flip))) ?_
    rintro ⟨_ | _⟩ hj x
    · exact (hσ₁ _).isHomInitial (RightTensored.isCoCartesianFibration h₁.1).1
        (congrArg (fun φ : M₀ ⟶ M₁ => φ.app (op ⦋0⦌) ((pullback.fst r₀ r₁).app _ x.1))
          (σ₁.incl_comp' (IsPullback.of_hasPullback r₀ r₁)))
    · exact absurd rfl hj

end FurtherTheory
