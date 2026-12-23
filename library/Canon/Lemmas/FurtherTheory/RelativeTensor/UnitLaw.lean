import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionColimits
import Canon.Lemmas.FurtherTheory.RelativeTensor.LocalizedBar
import Canon.Lemmas.FurtherTheory.RelativeTensor.SelfTensorProduct
import Canon.Lemmas.FurtherTheory.RelativeTensor.Universal

/-!
# The unit law of the relative tensor product

Let `p : A ⟶ N(Δᵒᵖ)` be a monoidal infinity-category with small colimits, which its tensor product
preserves in each variable.  For `M` cocontinuously tensored over `A` from the right, the action
exhibits `M` itself as the tensor product of `M` and `A` over `A`.  For `M = A` any functor out of
the bar construction that inverts the coCartesian edges and is the tensor product on pairs is
universal.

## Main results

* `FurtherTheory.isCocontinuouslyTensored_self`: the action of `A` on itself.
* `FurtherTheory.exists_isRelativeTensor_unit`: the unit law.
* `FurtherTheory.isRelativeTensor_of_isInvertibleEdge`: the tensor product of `A` with itself.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory

open StableRelativeTensor UnitBar

variable {A M : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A}

/-- A monoidal infinity-category with small colimits, which the tensor product preserves in each
variable, is cocontinuously tensored over itself. -/
theorem isCocontinuouslyTensored_self (hp : IsDeltaMonoidal 1 p)
    (hA : HasSmallColimits.{w} (deltaUnderlying 1 p : SSet.{w + 1}))
    (hpT : ∀ T, IsMonoidalProduct p T → PreservesColimitsInEachVariable.{w} T) :
    IsCocontinuouslyTensored.{w} p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) := by
  have hf : IsMonoidalFunctor p p (𝟙 A) := ⟨Category.id_comp p, fun _ he => he⟩
  have := quasicategory_nDelta_one.{w + 1}
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{w + 1}) := quasicategory_fibre _ _
  obtain ⟨S, -, hS⟩ := exists_isEquivalence_tensoredUnderlying_source hp hp hf.1
  refine ⟨LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hp hp hf, hA,
    hS.hasSmallColimits_iff.2 hA, hpT, fun T hT =>
      ModuleAlong.preservesColimitsInEachVariable_action hp hp hf ?_ hpT hT⟩
  have e : fibreMap (𝟙 A) hf.1 (NDelta.corolla 1) = 𝟙 (deltaUnderlying 1 p : SSet.{w + 1}) :=
    (cancel_mono (deltaUnderlying 1 p).ι).1 (Subcomplex.lift_ι _ _)
  exact e ▸ PresentableObj.preservesSmallColimits_id _

/-- **The unit law.**  For `M` cocontinuously tensored over `A` from the right there is a functor
`P` out of the bar construction `M ×_A A` that exhibits `M` as the tensor product of `M` and `A`
over `A`.  It localises the bar construction at the coCartesian edges, it has a section, and on
pairs it is the action `(m, a) ↦ m a`. -/
theorem exists_isRelativeTensor_unit (hr : IsCocontinuouslyTensored.{w} (reversedMonoidal p) r) :
    ∃ (P : pullback r (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ⟶
        (tensoredUnderlying p r : SSet.{w + 1})) (σ : (tensoredUnderlying p r : SSet.{w + 1}) ⟶
          fibre (barToBase p r (leftModuleOfFunctor.toAlgebra p (𝟙 A))) (NDelta.pt fun _ => ⦋0⦌)),
      IsRelativeTensor.{w} p r (leftModuleOfFunctor.toAlgebra p (𝟙 A)) P ∧
      IsLocalization P
        {e | IsCoCartesianEdge (barToBase p r (leftModuleOfFunctor.toAlgebra p (𝟙 A))) e} ∧
      AreNaturallyEquivalent (σ ≫ (fibre _ _).ι ≫ P) (𝟙 _) ∧
      ∀ {F D : (fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) : SSet.{w + 1}) ⟶ tensoredUnderlying p r}
        {T : (deltaUnderlying 1 p : SSet.{w + 1}) ⊗ (tensoredUnderlying p r : SSet.{w + 1}) ⟶
          (tensoredUnderlying p r : SSet.{w + 1})}
        {S : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) : SSet.{w + 1}) ⟶
          (deltaUnderlying 1 p : SSet.{w + 1})}
        (_ : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)) F)
        (_ : IsAssociatedFunctor (r ≫ p) (NDelta.edgeOf (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) D)
        (_ : AreNaturallyEquivalent D
          (lift (fibreMap r rfl (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) F ≫ T))
        (_ : S ≫ (deltaUnderlying 1 p).ι =
          (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source p (𝟙 A)),
        AreNaturallyEquivalent ((fibre _ _).ι ≫ P)
          (barEnds p r _ ≫ lift (snd _ _ ≫ S) (fst _ _) ≫ T) := by
  have h := hr.tensored
  have hp : IsDeltaMonoidal 1 p := by
    have := h.isDeltaMonoidal.reversedMonoidal
    rwa [RightTensored.reversedMonoidal_reversedMonoidal] at this
  have hA := RightTensored.hasSmallColimits_reversedMonoidal h.isDeltaMonoidal
    hr.hasSmallColimits_acting hr.product
  rw [RightTensored.reversedMonoidal_reversedMonoidal] at hA
  have hl := isCocontinuouslyTensored_self hp hA.1 hA.2
  have := quasicategory_nDelta_one.{w + 1}
  have := hp.isCoCartesianFibration.1
  have := (RightTensored.isCoCartesianFibration h).1
  have := hl.tensored.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{w + 1}) := quasicategory_fibre _ _
  obtain ⟨P, σ, hloc, hσP, hσ₁, hσ₂, hP⟩ := exists_unitFunctor h
  obtain ⟨F, D, T, hF, hD, hT, hTc⟩ := RightTensored.exists_action.{w} h
  obtain ⟨S, hS, hSe⟩ := exists_isEquivalence_tensoredUnderlying_source hp hp (Category.id_comp p)
  have hb : IsBalancedCocontinuous.{w} p r (leftModuleOfFunctor.toAlgebra p (𝟙 A)) P := by
    refine ⟨fun e he => isInvertibleEdge_of_isLocalization hloc he, _, ?_, hP hF hD hT hS⟩
    obtain ⟨_, _, -⟩ := id hSe
    rw [show lift (snd _ _ ≫ S) (fst _ _) = (β_ _ _).hom ≫ (S ⊗ₘ 𝟙 _) by ext1 <;> simp,
      Category.assoc]
    exact RightTensored.preservesColimitsInEachVariable_braiding
      (ModuleAlong.preservesColimitsInEachVariable_of_comp (isEquivalence_of_isIso (𝟙 _))
        hSe.preservesSmallColimits (PresentableObj.preservesSmallColimits_id _) (hTc hr.action)
        (by rw [Category.comp_id]; exact areNaturallyEquivalent_refl _))
  refine ⟨P, σ, ⟨hr, hl, inferInstance, ?_, hb, fun E _ hE => ⟨_, balancedRestriction_ι hb E,
    isEquivalence_balancedRestriction_of_isLocalization hb hloc (σ := σ ≫ (fibre _ _).ι)
      (by rwa [Category.assoc]) fun G ⟨_, H, hH, hGH⟩ => ?_⟩⟩, hloc, hσP, hP⟩
  · obtain ⟨e, -⟩ := RightTensored.exists_fibre_iso p r 0
    exact exists_isColimitCocone_of_iso e.symm hr.hasSmallColimits
  · rw [Category.assoc, FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent
      (hGH.comp_left σ), ← Category.assoc]
    have e := preservesSmallColimits_lift_comp_left (f := σ ≫ barEnds p r _ ≫ fst _ _)
      (g := σ ≫ barEnds p r _ ≫ snd _ _) hH
      ((FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent hσ₁).2
        (PresentableObj.preservesSmallColimits_id _)) hσ₂
    rwa [← comp_lift, ← comp_lift, lift_fst_snd, Category.comp_id] at e

/-- **The tensor product of `A` with itself.**  A functor out of the bar construction of the two
actions of `A` on itself that inverts the coCartesian edges and is the tensor product on pairs
exhibits the infinity-category underlying `A` as the tensor product of `A` with itself over `A`. -/
theorem isRelativeTensor_of_isInvertibleEdge (hp : IsDeltaMonoidal 1 p)
    (hA : HasSmallColimits.{w} (deltaUnderlying 1 p : SSet.{w + 1}))
    (hpT : ∀ T, IsMonoidalProduct p T → PreservesColimitsInEachVariable.{w} T)
    {m : pullback (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A))
        (leftModuleOfFunctor.toAlgebra p (𝟙 A)) ⟶ (deltaUnderlying 1 p : SSet.{w + 1})}
    (hm : ∀ e, IsCoCartesianEdge (barToBase p
      (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A))
        (leftModuleOfFunctor.toAlgebra p (𝟙 A))) e →
      InfinityCat.IsInvertibleEdge (Edge.mk' (m.app _ e)))
    {R : (tensoredUnderlying p
          (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A)) : SSet.{w + 1}) ⟶
        (deltaUnderlying 1 p : SSet.{w + 1})}
    {L : (tensoredUnderlying p (leftModuleOfFunctor.toAlgebra p (𝟙 A)) : SSet.{w + 1}) ⟶
        (deltaUnderlying 1 p : SSet.{w + 1})}
    {μ : (deltaUnderlying 1 p : SSet.{w + 1}) ⊗ (deltaUnderlying 1 p : SSet.{w + 1}) ⟶
        (deltaUnderlying 1 p : SSet.{w + 1})}
    (hR : R ≫ (deltaUnderlying 1 p).ι =
        (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source (reversedMonoidal p) (𝟙 A))
    (hL : L ≫ (deltaUnderlying 1 p).ι =
        (tensoredUnderlying p _).ι ≫ leftModuleOfFunctor.source p (𝟙 A))
    (hμ : IsMonoidalProduct p μ)
    (hmμ : AreNaturallyEquivalent ((fibre _ _).ι ≫ m) (barEnds p _ _ ≫ (R ⊗ₘ L) ≫ μ)) :
    IsRelativeTensor.{w} p (leftModuleOfFunctor.toAlgebra (reversedMonoidal p) (𝟙 A))
      (leftModuleOfFunctor.toAlgebra p (𝟙 A)) m := by
  have := quasicategory_nDelta_one.{w + 1}
  have := hp.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 p : SSet.{w + 1}) := quasicategory_fibre _ _
  have hA' := RightTensored.hasSmallColimits_reversedMonoidal hp hA hpT
  obtain ⟨P, σ, hP, hloc, hσP, hPT⟩ := exists_isRelativeTensor_unit
    (isCocontinuouslyTensored_self hp.reversedMonoidal hA'.1 hA'.2)
  have e := areNaturallyEquivalent_tensor_of_action hp hPT hR hL hμ
  obtain ⟨R', hR', hRe⟩ := exists_isEquivalence_rightSource hp hp (Category.id_comp p)
  obtain rfl : R = R' := (cancel_mono (deltaUnderlying 1 p).ι).1 (hR.trans hR'.symm)
  obtain ⟨t, ht⟩ := exists_factor_of_isLocalization hloc hm
  have e' := ((ht.comp_left (fibre _ _).ι).trans (hmμ.trans e.symm)).comp_left σ
  have e₁ := hσP.comp_right t
  have e₂ := hσP.comp_right R
  simp only [Category.assoc, Category.id_comp] at e' e₁ e₂
  have e₃ := ((e₁.symm.trans (e'.trans e₂)).symm.comp_left P).trans ht
  exact (hP.comp_isEquivalence hRe).of_areNaturallyEquivalent e₃

end FurtherTheory
