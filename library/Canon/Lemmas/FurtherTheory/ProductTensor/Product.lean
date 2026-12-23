import Canon.Lemmas.FurtherTheory.ProductTensor.ProductModule
import Canon.Lemmas.FurtherTheory.ProductTensor.ProductTarget

/-!
# Relative tensor products respect products

Let `M₀` and `M₁` be presentable with actions of `A` from the right, and `N` with one from the left.
The relative tensor product of `M₀ × M₁` with `N` is the product of those of `M₀` and `M₁`.

## Main results

* `FurtherTheory.isStableRelativeTensor_product`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat CobordismGeneral.Localisation

namespace FurtherTheory

variable {A M₀ M₁ N T₀ T₁ : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r₀ : M₀ ⟶ A} {r₁ : M₁ ⟶ A}
  {l : N ⟶ A}

/-- Functors to a product are equivalent if they agree in one factor and have initial values in the
other. -/
theorem natEquiv_of_fst {K : SSet.{u}} [Quasicategory T₀] [Quasicategory T₁] {F G : K ⟶ T₀ ⊗ T₁}
    (h : F ≫ fst _ _ = G ≫ fst _ _) (hF : ∀ k, IsHomInitial T₁ ((F ≫ snd _ _).app _ k))
    (hG : ∀ k, IsHomInitial T₁ ((G ≫ snd _ _).app _ k)) : NatEquiv F G := by
  have := quasicategory_tensorObj T₀ T₁
  have e := Operators.areNaturallyEquivalent_lift (areNaturallyEquivalent_refl (F ≫ fst _ _))
    (areNaturallyEquivalent_of_isHomInitial hF hG)
  rw [lift_comp_fst_snd, h, lift_comp_fst_snd] at e
  exact areNaturallyEquivalent_iff_natEquiv.1 e

/-- Functors to a product are equivalent if they agree in the second factor and have initial values
in the first. -/
theorem natEquiv_of_snd {K : SSet.{u}} [Quasicategory T₀] [Quasicategory T₁] {F G : K ⟶ T₀ ⊗ T₁}
    (h : F ≫ snd _ _ = G ≫ snd _ _) (hF : ∀ k, IsHomInitial T₀ ((F ≫ fst _ _).app _ k))
    (hG : ∀ k, IsHomInitial T₀ ((G ≫ fst _ _).app _ k)) : NatEquiv F G := by
  have := quasicategory_tensorObj T₀ T₁
  have e := Operators.areNaturallyEquivalent_lift (areNaturallyEquivalent_of_isHomInitial hF hG)
    (areNaturallyEquivalent_refl (F ≫ snd _ _))
  rw [lift_comp_fst_snd, h, lift_comp_fst_snd] at e
  exact areNaturallyEquivalent_iff_natEquiv.1 e

/-- **Relative tensor products respect products.** -/
theorem isStableRelativeTensor_product (h₀ : IsPresentablyLeftTensored.{w} (reversedMonoidal p) r₀)
    (h₁ : IsPresentablyLeftTensored.{w} (reversedMonoidal p) r₁) (hl : IsLeftTensored p l)
    {P₀ : pullback r₀ l ⟶ T₀} {P₁ : pullback r₁ l ⟶ T₁}
    (hP₀ : IsStableRelativeTensor.{w} p r₀ l P₀) (hP₁ : IsStableRelativeTensor.{w} p r₁ l P₁)
    (hT : ∃ _ : (T₀ ⊗ T₁).Quasicategory, InfinityCat.IsPresentable.{w} (T₀ ⊗ T₁))
    (hTs : SSet.IsStableCategory (T₀ ⊗ T₁)) :
    IsStableRelativeTensor.{w} p (pullback.fst r₀ r₁ ≫ r₀) l
      (lift (moduleBarMap l (F := pullback.fst r₀ r₁) rfl ≫ P₀)
        (moduleBarMap l (F := pullback.snd r₀ r₁) pullback.condition.symm ≫ P₁)) := by
  have hp := hl.isDeltaMonoidal.isCoCartesianFibration
  have sq := IsPullback.of_hasPullback r₀ r₁
  obtain ⟨hM, hf, hs⟩ := isLinearFunctor_fst_snd hp h₀.1 h₁.1
  have hMc : ∀ e, IsCoCartesianEdge ((pullback.fst r₀ r₁ ≫ r₀) ≫ p) e →
      IsCoCartesianEdge p ((pullback.fst r₀ r₁ ≫ r₀).app _ e) :=
    fun e he => RightTensored.isCoCartesianEdge_map h₀.1 _ (hf.2 e he)
  obtain ⟨σ₀, hσ₀, hi₀⟩ := exists_lowerSection h₀
  obtain ⟨σ₁, hσ₁, hi₁⟩ := exists_lowerSection h₁
  obtain ⟨_, hT₀⟩ := hP₀.1
  obtain ⟨_, hT₁⟩ := hP₁.1
  obtain ⟨z₀, hz₀⟩ := exists_isHomInitial_of_hasSmallColimits hT₀.1
  obtain ⟨z₁, hz₁⟩ := exists_isHomInitial_of_hasSmallColimits hT₁.1
  obtain ⟨τ₀, hτ₀⟩ := LowerSection.exists_of_isHomInitial hz₀
  obtain ⟨τ₁, hτ₁⟩ := LowerSection.exists_of_isHomInitial hz₁
  have hJ : ∀ n, Small.{w} ((DiscreteDiagram.sset (ULift.{u} Bool)).obj n) := fun _ =>
    inferInstanceAs (Small.{w} (ULift.{u} Bool))
  have hinclf := isLinearFunctor_incl sq hp.1 h₀.1 h₁.1 hσ₁
  have hincls : IsLinearFunctor p r₁ (pullback.fst r₀ r₁ ≫ r₀) (σ₀.incl sq.flip) :=
    sq.w ▸ isLinearFunctor_incl sq.flip hp.1 h₁.1 h₀.1 hσ₀
  let s := σ₀.splitting σ₁ sq
  let r' : ∀ j : ULift.{u} Bool, pieces M₀ M₁ j ⟶ A := pairRec r₀ r₁
  let P : ∀ j : ULift.{u} Bool, pullback (r' j) l ⟶ pieces T₀ T₁ j := pairRec P₀ P₁
  have hcyl : ∀ j, s.cyl j ≫ pullback.fst r₀ r₁ ≫ r₀ = fst _ _ ≫ pullback.fst r₀ r₁ ≫ r₀ := by
    rintro ⟨_ | _⟩
    · change σ₁.fill sq ≫ _ = _
      rw [reassoc_of% σ₁.fill_comp sq]
    · change σ₀.fill sq.flip ≫ _ = _
      rw [sq.w, reassoc_of% σ₀.fill_comp sq.flip]
  have hTc := preservesSmallColimits_fst_snd.{w} (fun _ hK => hT₀.hasColimitsOfShape hK)
    (fun _ hK => hT₁.hasColimitsOfShape hK)
  have hti₀ := LowerSection.preservesSmallColimits_incl_snd.{w} (S := T₀) hτ₁
  have hti₁ := LowerSection.preservesSmallColimits_incl_fst.{w} (T := T₁) hτ₀
  have hpc := preservesSmallColimits_underlying_fst_snd h₀ h₁ hf hs
  refine isStableRelativeTensor_of_splitting (r := pullback.fst r₀ r₁ ≫ r₀) (r' := r') (s := s)
    (P := P) (t := τ₀.prodSplitting τ₁) hM hMc
    (pairRec (RightTensored.isCoCartesianFibration h₀.1)
      (RightTensored.isCoCartesianFibration h₁.1))
    (pairRec (RightTensored.isCoCartesianEdge_map h₀.1) (RightTensored.isCoCartesianEdge_map h₁.1))
    hl (pairRec hf hs) (pairRec hinclf hincls) hcyl (isAdditive_fibre_splitting h₀ h₁ hi₀ hi₁ _ _ _)
    (pairRec (preservesSmallColimits_underlying_incl_fst h₀ h₁ hi₁ hinclf)
      (preservesSmallColimits_underlying_incl_snd h₀ h₁ hi₀ hincls)) (pairRec hP₀ hP₁)
    (LowerSection.isAdditive_prodSplitting hτ₀ hτ₁ (hT₀.hasColimitsOfShape hJ)
      (hT₁.hasColimitsOfShape hJ)) (pairRec hTc.1 hTc.2)
    (pairRec hti₀ hti₁)
    (isBalancedCocontinuous_lift hM.1 hl.isCoCartesianFibration.1
      (isBalancedCocontinuous_moduleBarMap_comp hM hMc hl hf hpc.1 hP₀.2.2.1)
      (isBalancedCocontinuous_moduleBarMap_comp hM hMc hl hs hpc.2 hP₁.2.2.1))
    (pairRec (lift_fst _ _) (lift_snd _ _)) (pairRec ?_ ?_) hT hTs
  · refine natEquiv_of_fst (F := moduleBarMap l hinclf.1 ≫ _)
      (G := P₀ ≫ τ₁.incl (LowerSection.isPullback_prod T₀ T₁)) ?_ (fun v => ?_)
        fun v => LowerSection.isHomInitial_incl_snd hτ₁ _
    · rw [Category.assoc, lift_fst, ← Category.assoc, moduleBarMap_comp_eq_id _ _ (σ₁.incl_comp sq),
        Category.id_comp, Category.assoc, τ₁.incl_comp, Category.comp_id]
    · refine isHomInitial_app_of_hasInitialEntries h₁.1 hl hP₁.2.2.1
        (v := (moduleBarMap l hinclf.1 ≫ moduleBarMap l hs.1).app _ v) ?_
      have e : (moduleBarMap l hinclf.1 ≫ moduleBarMap l hs.1) ≫ pullback.fst r₁ l =
          pullback.fst r₀ l ≫ r₀ ≫ σ₁.sec := by
        rw [Category.assoc, moduleBarMap_fst, reassoc_of% moduleBarMap_fst hinclf.1, σ₁.incl_comp']
      rw [← NatTrans.comp_app_apply, e]
      exact hi₁ _
  · refine natEquiv_of_snd (F := moduleBarMap l hincls.1 ≫ _)
      (G := P₁ ≫ τ₀.incl (LowerSection.isPullback_prod T₀ T₁).flip) ?_ (fun v => ?_)
        fun v => LowerSection.isHomInitial_incl_fst hτ₀ _
    · rw [Category.assoc, lift_snd, ← Category.assoc,
        moduleBarMap_comp_eq_id _ _ (σ₀.incl_comp sq.flip), Category.id_comp, Category.assoc,
        τ₀.incl_comp, Category.comp_id]
    · refine isHomInitial_app_of_hasInitialEntries h₀.1 hl hP₀.2.2.1
        (v := (moduleBarMap l hincls.1 ≫ moduleBarMap l hf.1).app _ v) ?_
      have e : (moduleBarMap l hincls.1 ≫ moduleBarMap l hf.1) ≫ pullback.fst r₀ l =
          pullback.fst r₁ l ≫ r₁ ≫ σ₀.sec := by
        rw [Category.assoc, moduleBarMap_fst, reassoc_of% moduleBarMap_fst hincls.1, σ₀.incl_comp']
      rw [← NatTrans.comp_app_apply, e]
      exact hi₀ _

end FurtherTheory
