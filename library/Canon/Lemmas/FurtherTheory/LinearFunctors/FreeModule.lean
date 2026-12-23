import Canon.Lemmas.FurtherTheory.LinearFunctors.LinearSection
import Canon.Lemmas.SSet.FunctorComplexVertex

/-!
# Linear functors out of a monoidal infinity-category

A monoidal infinity-category `A` is a free module of rank one over itself.  Let a monoidal functor
`f : A ⟶ B` make `B` a module over `A`.  A linear functor from `A` to `B` is determined by its value
`b` at the unit, as the functor `a ↦ f a ⊗ b`, and every object of `B` is such a value.

## Main results

* `FurtherTheory.UnitValue.areNaturallyEquivalent_unit_action`: the unit acts as the identity.
* `FurtherTheory.UnitValue.isEquivalence_evalAt_unit`
* `FurtherTheory.UnitValue.preservesSmallColimits_underlying_of_unit`
* `FurtherTheory.UnitValue.isEquivalence_evalAt_unit_cocontinuous`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.SectionKan leftModuleOfFunctor FurtherTheory.ModuleAlong
open FoundationalLemmas.MonoidalTensor FoundationalLemmas.PrL
open LanglandsTheory.RankOne (isLeftTensored_leftModuleOfFunctor)
open MonoidalClosed (uncurry uncurry_natural_left uncurry_pre uncurry_eq)

namespace FurtherTheory.UnitValue

section Values

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {r' : N ⟶ A}

/-- The marked source of an object of `A` over itself. -/
theorem source₀_app_val (x : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌) :
    ((source₀ p).app _ x).1 = (source p (𝟙 A)).app _ x.1 :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (source₀_ι (p := p)) (op ⦋0⦌)) x :)

/-- The value at an object of the functor underlying a linear functor. -/
theorem evalAt_app_val {Z : ((ihom M).obj N).Subcomplex} (h : Z ≤ linearFunctors p r r')
    (F : (Z : SSet.{u}) _⦋0⦌) (x : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    ((Subcomplex.homOfLE h ≫ linearFunctorsForget p r r' ≫ SSet.evalAt _ x).app _ F).1 =
      ((homVertexEquiv _ _).symm F.1).app _ x.1 := by
  have e : linearFunctorsForget p r r' ≫ SSet.evalAt _ x ≫ (tensoredUnderlying p r').ι =
      (linearFunctors p r r').ι ≫ SSet.evalAt _ x.1 := by
    rw [linearFunctorsForget_comp_evalAt, ← SSet.curry_comp_evalAt, MonoidalClosed.curry_uncurry]
  have e' := (ConcreteCategory.congr_hom (NatTrans.congr_app e (op ⦋0⦌))
    ((Subcomplex.homOfLE h).app _ F) :)
  exact e'.trans (evalAt_app_eq_homOfVertex_app F.1 x.1)

end Values

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- **The unit of `A` acts on `B` as the identity.** -/
theorem areNaturallyEquivalent_unit_action (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q)
    (hf : IsMonoidalFunctor p q f) {T} (hT : IsActionFunctor p (toAlgebra q f) T)
    {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (hx : IsMonoidalUnit p x) :
    AreNaturallyEquivalent (lift (SSet.const x) (𝟙 _) ≫ T) (𝟙 _) := by
  obtain ⟨T₂, hT₂⟩ := hq.exists_isMonoidalProduct
  let g : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 q := fibreMap f hf.1 _
  let S : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶ deltaUnderlying 1 q :=
    fibreSource hf.1 0
  obtain ⟨_, _, R, hSR, -⟩ : InfinityCat.IsEquivalence S :=
    isEquivalence_fibreSource_zero hp hq hf.1
  have h₁ : AreNaturallyEquivalent (lift (SSet.const x) (𝟙 _) ≫ T ≫ S)
      (lift (SSet.const x) (𝟙 _) ≫ (g ⊗ₘ S) ≫ T₂) :=
    (areNaturallyEquivalent_action hp hf hT hT₂).comp_left _
  have h₂ := (areNaturallyEquivalent_unit_left hT₂ (isMonoidalUnit_fibreMap hq hf hx)).comp_left S
  rw [comp_lift_assoc, comp_const, Category.comp_id] at h₂
  rw [lift_map_assoc, const_comp, Category.id_comp] at h₁
  have h₃ := (h₁.trans h₂).comp_right R
  have h₄ := hSR.comp_left (lift (SSet.const x) (𝟙 _) ≫ T)
  rw [Category.comp_id] at h₄
  simp only [Category.assoc] at h₃ h₄ ⊢
  exact h₄.trans (h₃.trans hSR.symm)

variable (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f)
  {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
  (hu : IsMonoidalUnit p ((source₀ p).app _ u₀))

include hp hq hf hu

/-- The unit of `A` acts on `B` by an equivalence. -/
theorem isEquivalence_unit_left (E : Tensors p (toAlgebra q f)) :
    InfinityCat.IsEquivalence (lift (SSet.const u₀) (𝟙 _) ≫ E.value₀) := by
  obtain ⟨T, hT⟩ := hq.exists_isMonoidalProduct
  let S : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶ deltaUnderlying 1 q :=
    fibreSource hf.1 0
  have hS : InfinityCat.IsEquivalence S := isEquivalence_fibreSource_zero hp hq hf.1
  obtain ⟨_, _, -⟩ := id hS
  refine hS.of_comp_right (hS.of_areNaturallyEquivalent (AreNaturallyEquivalent.symm ?_))
  have h₁ := areNaturallyEquivalent_lift_value₀ hp hf E hT (SSet.const u₀) (𝟙 _)
  have h₂ := (areNaturallyEquivalent_unit_left hT (isMonoidalUnit_fibreMap hq hf hu)).comp_left S
  rw [comp_lift_assoc, comp_const, Category.comp_id] at h₂
  rw [const_comp, Category.id_comp] at h₁
  rw [Category.assoc]
  exact h₁.trans h₂

/-- **The linear functors from `A` to `B` are the objects of `B`**: taking the value at the unit is
an equivalence. -/
theorem isEquivalence_evalAt_unit
    (h : linearFunctorsOn p (toAlgebra p (𝟙 A)) (toAlgebra q f) (fun _ => True) ≤
      linearFunctors p (toAlgebra p (𝟙 A)) (toAlgebra q f)) :
    InfinityCat.IsEquivalence (Subcomplex.homOfLE h ≫
      linearFunctorsForget p (toAlgebra p (𝟙 A)) (toAlgebra q f) ≫ SSet.evalAt _ u₀) := by
  have hM := isLeftTensored_leftModuleOfFunctor hp hq hf
  have hA := isLeftTensored_leftModuleOfFunctor hp hp (isMonoidalFunctor_id p)
  have := hM.isIsofibration.2.2.1
  obtain ⟨F⟩ := nonempty_tensors hA
  obtain ⟨E⟩ := nonempty_tensors hM
  have hQ := F.isLinearFunctor hA u₀
  have hQe : InfinityCat.IsEquivalence hQ.underlying :=
    F.underlying_eq hQ ▸ isEquivalence_unit_right F hp hu
  let s := toAlgebra q f
  let M₀ := tensoredUnderlying p s
  let Lin := linearFunctorsOn p (toAlgebra p (𝟙 A)) s fun _ => True
  obtain ⟨Fr, hFr⟩ := exists_hom_linearFunctorsOn (P := fun _ => True) E.value E.value_comp
    fun m => ⟨E.isLinearFunctor hM m, trivial⟩
  have hLin : uncurry Lin.ι ≫ s = fst _ _ ≫ toAlgebra p (𝟙 A) :=
    uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
  generalize hev₀ : Subcomplex.homOfLE h ≫ linearFunctorsForget p _ s ≫ SSet.evalAt _ u₀ = ev
  have hev : ev ≫ M₀.ι = lift (SSet.const u₀.1) (𝟙 _) ≫ uncurry Lin.ι := by
    rw [← hev₀, Category.assoc, Category.assoc, linearFunctorsForget_comp_evalAt,
      ← Subcomplex.homOfLE_ι h, uncurry_natural_left, lift_whiskerLeft_assoc, comp_lift_assoc,
      comp_const, Category.comp_id, Category.id_comp]
  have h₁ : InfinityCat.IsEquivalence (ev ≫ Fr) := by
    obtain ⟨η, η₀, η₁, hη, hηi⟩ := exists_comparison hM F E u₀ (uncurry Lin.ι) hLin (fun G => by
      rw [← homVertexEquiv_symm_family Lin.ι G]
      exact (linearFunctorsOn_vertex G).1) ev hev
    refine (hQ.isEquivalence_linearRestriction hA hA hM hQe).of_areNaturallyEquivalent
      (AreNaturallyEquivalent.symm ?_)
    refine areNaturallyEquivalent_linearFunctorsOn hM hA.isCoCartesianFibration η ?_ ?_ hη
      fun m x => isInvertibleEdge_of_edge_eq rfl (hηi (m.1, x))
    · rw [η₀, Category.assoc, uncurry_natural_left, hFr]
    · rw [η₁, linearRestriction_ι, uncurry_natural_left, uncurry_pre, uncurry_eq, ← Category.assoc,
        ← whisker_exchange, Category.assoc]
  have h₂ : Fr ≫ ev = lift (SSet.const u₀) (𝟙 _) ≫ E.value₀ := by
    have h : Fr ≫ lift (SSet.const u₀.1) (𝟙 _) ≫ uncurry Lin.ι =
        lift (SSet.const u₀.1) (𝟙 _) ≫ uncurry (Fr ≫ Lin.ι) := by
      rw [uncurry_natural_left, lift_whiskerLeft_assoc, comp_lift_assoc, comp_const,
        Category.comp_id, Category.id_comp]
    rw [← cancel_mono M₀.ι, Category.assoc, Category.assoc, hev, E.value₀_ι, h, hFr,
      lift_whiskerRight_assoc, const_comp]
    rfl
  exact (h₂ ▸ isEquivalence_unit_left hp hq hf hu E).of_two_out_of_six h₁

variable (hqc : ∀ T, IsMonoidalProduct q T → PreservesColimitsInEachVariable.{w} T)
  (hfc : SSet.PreservesSmallColimits.{w} (fibreMap f hf.1 (NDelta.corolla 1)))

include hqc hfc

/-- **The linear functors from `A` to `B` preserve small colimits**, if `f` does and the tensor
product of `B` does in each variable. -/
theorem preservesSmallColimits_underlying_of_unit
    {G : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor q f}
    (hG : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra q f) G) :
    SSet.PreservesSmallColimits.{w} hG.underlying := by
  have hM := isLeftTensored_leftModuleOfFunctor hp hq hf
  have hA := isLeftTensored_leftModuleOfFunctor hp hp (isMonoidalFunctor_id p)
  have := hM.isCoCartesianFibration.1
  obtain ⟨F⟩ := nonempty_tensors hA
  obtain ⟨E⟩ := nonempty_tensors hM
  obtain ⟨T, hT⟩ := hq.exists_isMonoidalProduct
  have hQ := F.isLinearFunctor hA u₀
  have hQe : InfinityCat.IsEquivalence hQ.underlying :=
    F.underlying_eq hQ ▸ isEquivalence_unit_right F hp hu
  let A₀ := tensoredUnderlying p (toAlgebra p (𝟙 A))
  let M₀ := tensoredUnderlying p (toAlgebra q f)
  let S : (M₀ : SSet.{u}) ⟶ deltaUnderlying 1 q := fibreSource hf.1 0
  have hS : InfinityCat.IsEquivalence S := isEquivalence_fibreSource_zero hp hq hf.1
  obtain ⟨_, _, -⟩ := id hS
  obtain ⟨_, _, -⟩ := id (isEquivalence_source₀ hp)
  let x := hG.underlying.app _ u₀
  obtain ⟨η, η₀, η₁, hη, hηi⟩ := exists_comparison (K := Δ[0]) hM F E u₀ (fst _ _ ≫ G)
    (by rw [Category.assoc, hG.1]) (fun k => by rwa [lift_fst_assoc, Category.id_comp])
    (SSet.const x) (by
      rw [lift_fst_assoc, const_comp, const_comp]
      rfl)
  have h₁ : AreNaturallyEquivalent (lift (𝟙 _) (SSet.const x) ≫ E.value₀)
      (hQ.underlying ≫ hG.underlying) := by
    refine areNaturallyEquivalent_lift_fibre
      (lift A₀.ι (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫ η) ?_ ?_ ?_
      (hηi.restrict _)
    · rw [ι₀_comp_assoc, η₀, Category.assoc, E.value₀_ι, lift_whiskerLeft_assoc,
        lift_whiskerRight_assoc, const_comp, SSet.const_app_vertex, Category.id_comp]
    · rw [ι₁_comp_assoc, η₁, lift_whiskerRight_assoc, lift_fst_assoc]
      rfl
    · rw [Category.assoc, reassoc_of% hη, whiskerRight_fst_assoc, lift_fst_assoc, fibre_ι_comp,
        comp_const]
  have h₂ := areNaturallyEquivalent_lift_value₀ hp hf E hT (𝟙 _) (SSet.const x)
  rw [Category.id_comp, const_comp] at h₂
  have hc := PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp
    (isEquivalence_source₀ hp).preservesSmallColimits hfc) ((hqc T hT).1 (S.app _ x))
  rw [comp_lift_assoc, comp_const, Category.comp_id] at hc
  have hc' := (preservesSmallColimits_iff_of_areNaturallyEquivalent h₁).1
    (preservesSmallColimits_of_comp hS (by
      rw [Category.assoc]
      exact (preservesSmallColimits_iff_of_areNaturallyEquivalent h₂).2 hc))
  obtain ⟨_, _, R, hR, hR'⟩ := id hQe
  have e := hR'.comp_right hG.underlying
  rw [Category.assoc, Category.id_comp] at e
  exact (preservesSmallColimits_iff_of_areNaturallyEquivalent e).1
    (PresentableObj.preservesSmallColimits_comp (IsEquivalence.preservesSmallColimits
      ⟨‹_›, ‹_›, _, hR'.symm, hR.symm⟩) hc')

/-- **The linear functors from `A` to `B` that preserve small colimits are the objects of `B`**:
taking the value at the unit is an equivalence. -/
theorem isEquivalence_evalAt_unit_cocontinuous
    (h : cocontinuousLinearFunctors.{w} p (toAlgebra p (𝟙 A)) (toAlgebra q f) ≤
      linearFunctors p (toAlgebra p (𝟙 A)) (toAlgebra q f)) :
    InfinityCat.IsEquivalence (Subcomplex.homOfLE h ≫
      linearFunctorsForget p (toAlgebra p (𝟙 A)) (toAlgebra q f) ≫ SSet.evalAt _ u₀) := by
  have e : cocontinuousLinearFunctors.{w} p (toAlgebra p (𝟙 A)) (toAlgebra q f) =
      linearFunctorsOn p (toAlgebra p (𝟙 A)) (toAlgebra q f) fun _ => True := by
    rw [cocontinuousLinearFunctors_eq, linearFunctorsOn_eq, linearFunctorsOn_eq]
    exact congrArg _ (funext fun F => propext (and_congr_right fun h => ⟨fun _ => trivial, fun _ =>
      ⟨h, preservesSmallColimits_underlying_of_unit hp hq hf hu hqc hfc h⟩⟩))
  revert h
  rw [e]
  exact isEquivalence_evalAt_unit hp hq hf hu

end FurtherTheory.UnitValue
