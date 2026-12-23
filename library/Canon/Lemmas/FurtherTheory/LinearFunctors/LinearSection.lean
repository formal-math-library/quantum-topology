import Canon.Lemmas.FurtherTheory.LinearFunctors.UnitValue
import Canon.Lemmas.FurtherTheory.ModuleAlong.ModuleMap

/-!
# Linear endofunctors along a monoidal functor with a linear section

A monoidal functor `f : A ⟶ B` makes `B` a module over `A`.  Let `z` be a functor of modules from
`B` to `A` with `f (z b) = b`.  Then `A` acts on `B` as `B` does: an endofunctor of `B` that is
linear over `A` is determined by its value at the unit, and every object `b` is the value of
`- ⊗ b`.  All of them preserve the colimits that the tensor product of `B` preserves.

## Main results

* `FurtherTheory.UnitValue.exists_isEquivalence_linearFunctorsOn_of_section`
* `FurtherTheory.UnitValue.preservesSmallColimits_underlying_of_section`
* `FurtherTheory.UnitValue.exists_isEquivalence_cocontinuousLinearFunctors_of_section`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.SectionKan leftModuleOfFunctor FurtherTheory.ModuleAlong
open FoundationalLemmas.MonoidalTensor FoundationalLemmas.PrL
open LanglandsTheory.RankOne (isLeftTensored_leftModuleOfFunctor)
open MonoidalClosed (uncurry uncurry_natural_left uncurry_pre uncurry_eq)

namespace FurtherTheory.UnitValue

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

/-- Monoidal functors preserve units. -/
theorem isMonoidalUnit_fibreMap (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f)
    {x : (deltaUnderlying 1 p : SSet.{u}) _⦋0⦌} (hx : IsMonoidalUnit p x) :
    IsMonoidalUnit q ((fibreMap f hf.1 (NDelta.corolla 1)).app _ x) := by
  obtain ⟨-, U, y, e, hU, he⟩ := hx
  have hB := hq.isCoCartesianFibration
  have := hB.1
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨V, hV⟩ : ∃ V : _ ⟶ (deltaUnderlying 1 q : SSet.{u}),
      IsAssociatedFunctor q (NDelta.edgeOf (SimplexCategory.σ 0)) V :=
    IsAssociatedFunctor.exists_of_isCoCartesianFibration hB _
  have h : AreNaturallyEquivalent (fibreMap f hf.1 _ ≫ V) (U ≫ fibreMap f hf.1 _) :=
    hU.areNaturallyEquivalent_fibreMap hB f hf.1 hf.2 hV
  obtain ⟨e', he'⟩ := h.exists_edge y
  obtain ⟨g, hg⟩ := exists_isInvertibleEdge_composite he' (he.map (fibreMap f hf.1 _))
  exact ⟨hq, V, _, g, hV, hg⟩

/-- In `B`, as a module over `A`, the tensor products are `f a ⊗ b`. -/
theorem areNaturallyEquivalent_lift_value₀ (hp : IsDeltaMonoidal 1 p)
    (hf : IsMonoidalFunctor p q f) (E : Tensors p (toAlgebra q f))
    {T : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      deltaUnderlying 1 q} (hT : IsMonoidalProduct q T) {K : SSet.{u}}
    (a : K ⟶ tensoredUnderlying p (toAlgebra p (𝟙 A)))
    (b : K ⟶ tensoredUnderlying p (toAlgebra q f)) :
    AreNaturallyEquivalent (Y := (deltaUnderlying 1 q : SSet.{u}))
      (lift a b ≫ E.value₀ ≫ fibreSource hf.1 0)
      (lift (a ≫ source₀ p ≫ fibreMap f hf.1 (NDelta.corolla 1)) (b ≫ fibreSource hf.1 0) ≫ T) := by
  have hM := isLeftTensored_leftModuleOfFunctor hp hT.1 hf
  have := hT.1.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u}) := quasicategory_fibre q _
  obtain ⟨T', hT'⟩ := ModuleAlong.exists_isActionFunctor hM
  let g : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 q := fibreMap f hf.1 _
  let S : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶ deltaUnderlying 1 q :=
    fibreSource hf.1 0
  have h₁ := ((E.areNaturallyEquivalent_value hM hT' E.value₀_ι).comp_right S).comp_left (lift a b)
  have h₂ : AreNaturallyEquivalent (lift (a ≫ source₀ p) b ≫ T' ≫ S)
      (lift (a ≫ source₀ p) b ≫ (g ⊗ₘ S) ≫ T) :=
    (areNaturallyEquivalent_action hp hf hT' hT).comp_left _
  have e : lift a b ≫ (source₀ p ▷ _ ≫ T') ≫ S = lift (a ≫ source₀ p) b ≫ T' ≫ S := by
    rw [Category.assoc, lift_whiskerRight_assoc]
  rw [lift_map_assoc, Category.assoc] at h₂
  exact h₁.trans (e ▸ h₂)

variable (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 q) (hf : IsMonoidalFunctor p q f)
  {z : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor p (𝟙 A)}
  (hz : IsLinearFunctor p (toAlgebra q f) (toAlgebra p (𝟙 A)) z)
  (hzf : z ≫ source p (𝟙 A) ≫ f = source q f)

include hzf

/-- The objects of a section of `f`, read in `B`. -/
theorem underlying_comp_source₀ : hz.underlying ≫ source₀ p ≫
    fibreMap f hf.1 (NDelta.corolla 1) = fibreSource hf.1 0 := by
  have h₁ : fibreMap f hf.1 (NDelta.corolla 1) ≫ (deltaUnderlying 1 q).ι =
    (deltaUnderlying 1 p).ι ≫ f := Subcomplex.lift_ι _ _
  have h₂ : hz.underlying ≫ (tensoredUnderlying p (toAlgebra p (𝟙 A))).ι =
    (tensoredUnderlying p (toAlgebra q f)).ι ≫ z := rfl
  refine (cancel_mono (deltaUnderlying 1 q).ι).1 (Eq.trans ?_ (fibreSource_ι hf.1 0).symm)
  rw [Category.assoc, Category.assoc, h₁, reassoc_of% source₀_ι, reassoc_of% h₂, hzf]

include hp hq hf hz

/-- There is a unit `x₀` of `B` and a linear functor `Q` of `B`, an equivalence, such that for each
linear functor `G` of `B`, in a family, `G (Q b)` is `b ⊗ G x₀`. -/
theorem exists_comparison_of_section (E : Tensors p (toAlgebra q f)) :
    ∃ (x₀ : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) _⦋0⦌)
      (Q : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q f)
      (hQ : IsLinearFunctor p (toAlgebra q f) (toAlgebra q f) Q),
      IsMonoidalUnit q ((fibreSource hf.1 0).app _ x₀) ∧
      InfinityCat.IsEquivalence hQ.underlying ∧
      InfinityCat.IsEquivalence (lift (SSet.const (hz.underlying.app _ x₀)) (𝟙 _) ≫ E.value₀) ∧
      ∀ {K : SSet.{u}} (G : leftModuleOfFunctor q f ⊗ K ⟶ leftModuleOfFunctor q f),
        G ≫ toAlgebra q f = fst _ _ ≫ toAlgebra q f →
        (∀ k : K _⦋0⦌, IsLinearFunctor p (toAlgebra q f) (toAlgebra q f)
          (lift (𝟙 _) (SSet.const k) ≫ G)) →
        ∀ v : K ⟶ (tensoredUnderlying p (toAlgebra q f) : SSet.{u}),
          v ≫ (tensoredUnderlying p (toAlgebra q f)).ι = lift (SSet.const x₀.1) (𝟙 K) ≫ G →
          ∃ η : (leftModuleOfFunctor q f ⊗ K) ⊗ Δ[1] ⟶ leftModuleOfFunctor q f,
            ι₀ ≫ η = (z ⊗ₘ v) ≫ E.value ∧ ι₁ ≫ η = Q ▷ K ≫ G ∧
              η ≫ toAlgebra q f = fst _ _ ≫ fst _ _ ≫ toAlgebra q f ∧
                IsInvertibleTransformation η := by
  have hid := isMonoidalFunctor_id p
  have hA := isLeftTensored_leftModuleOfFunctor hp hp hid
  obtain ⟨F⟩ := nonempty_tensors hA
  obtain ⟨u₀, hu⟩ := exists_unit hp
  obtain ⟨T₀, hT₀⟩ := hp.exists_isMonoidalProduct
  obtain ⟨T, hT⟩ := hq.exists_isMonoidalProduct
  have hP := F.isLinearFunctor hA u₀
  -- `f`, as a functor of modules
  obtain ⟨i, hi₁, hi₂⟩ := exists_moduleMap (F := 𝟙 A) (F' := f) (φ := 𝟙 A) hf rfl
  have his : i ≫ source q f = source p (𝟙 A) ≫ f := by
    have h := congrArg (· ≫ arrowEnd B 0) hi₂
    simp only [Category.assoc, map_arrowEnd] at h
    exact h
  have hi := isLinearFunctor_moduleMap hp.isCoCartesianFibration hp.isCoCartesianFibration
    hq.isCoCartesianFibration hid hf hf (hi₁.trans (Category.comp_id _)) his
  let g : (deltaUnderlying 1 p : SSet.{u}) ⟶ deltaUnderlying 1 q := fibreMap f hf.1 _
  let S : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶ deltaUnderlying 1 q :=
    fibreSource hf.1 0
  have hS : InfinityCat.IsEquivalence S := isEquivalence_fibreSource_zero hp hq hf.1
  obtain ⟨_, _, -⟩ := id hS
  obtain ⟨_, _, -⟩ := id (isEquivalence_source₀ hp)
  have hzS : hz.underlying ≫ source₀ p ≫ g = S := underlying_comp_source₀ hf hz hzf
  have hiS : hi.underlying ≫ S = source₀ p ≫ g := by
    have hg : g ≫ (deltaUnderlying 1 q).ι = (deltaUnderlying 1 p).ι ≫ f := Subcomplex.lift_ι _ _
    have hSι : S ≫ (deltaUnderlying 1 q).ι = (tensoredUnderlying p _).ι ≫ source q f :=
      fibreSource_ι hf.1 0
    have hiι : hi.underlying ≫ (tensoredUnderlying p _).ι = (tensoredUnderlying p _).ι ≫ i := rfl
    rw [← cancel_mono (deltaUnderlying 1 q).ι, Category.assoc, Category.assoc, hSι, hg,
      reassoc_of% hiι, his, reassoc_of% source₀_ι]
  let x₀ := hi.underlying.app _ u₀
  have hx : IsMonoidalUnit q (S.app _ x₀) :=
    (congrArg (fun φ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) ⟶
      deltaUnderlying 1 q => IsMonoidalUnit q (φ.app _ u₀)) hiS).mpr
        (isMonoidalUnit_fibreMap hq hf hu)
  refine ⟨x₀, _, hz.comp (hP.comp hi), hx, ?_, ?_, fun {K} G hG hGl v hv => ?_⟩
  · rw [hz.underlying_comp (hP.comp hi), hP.underlying_comp hi, F.underlying_eq hP]
    refine hS.of_comp_right (hS.of_areNaturallyEquivalent (AreNaturallyEquivalent.symm ?_))
    have h₁ := (areNaturallyEquivalent_value₀ F hp hT₀).comp_left (lift (𝟙 _) (SSet.const u₀))
    have h₂ := (areNaturallyEquivalent_unit_right hT₀ hu).comp_left (source₀ p)
    rw [comp_lift_assoc, comp_const, Category.comp_id] at h₂
    rw [lift_map_assoc, Category.id_comp, const_comp] at h₁
    have h := ((h₁.trans h₂).comp_left hz.underlying).comp_right g
    simp only [Category.assoc] at h ⊢
    rw [hiS, ← hzS]
    exact h
  · refine hS.of_comp_right (hS.of_areNaturallyEquivalent (AreNaturallyEquivalent.symm ?_))
    have h₁ := areNaturallyEquivalent_lift_value₀ hp hf E hT (SSet.const x₀ ≫ hz.underlying) (𝟙 _)
    have h₂ := (areNaturallyEquivalent_unit_left hT hx).comp_left S
    rw [comp_lift_assoc, comp_const, Category.comp_id, ← const_comp] at h₂
    rw [Category.assoc, underlying_comp_source₀ hf hz hzf, const_comp, Category.id_comp] at h₁
    rw [Category.assoc]
    exact h₁.trans h₂
  · obtain ⟨η, η₀, η₁, hη, hηi⟩ := exists_comparison
      (isLeftTensored_leftModuleOfFunctor hp hq hf) F E u₀ (i ▷ K ≫ G) (by
        rw [Category.assoc, hG, whiskerRight_fst_assoc, hi.1]) (fun k => by
        have h := hi.comp (hGl k)
        rw [comp_lift_assoc, comp_const, Category.comp_id] at h
        rwa [lift_whiskerRight_assoc, Category.id_comp]) v (by
        rw [hv, lift_whiskerRight_assoc, const_comp]
        rfl)
    refine ⟨(z ▷ K) ▷ Δ[1] ≫ η, ?_, ?_, ?_, hηi.restrict (z ▷ K)⟩
    · rw [ι₀_comp_assoc, η₀, MonoidalCategory.tensorHom_def, Category.assoc]
    · simp only [ι₁_comp_assoc, η₁, comp_whiskerRight, Category.assoc]
    · rw [Category.assoc, hη, whiskerRight_fst_assoc, whiskerRight_fst_assoc, hz.1]

/-- **The linear endofunctors of `B` are its objects**: taking the value at the unit is an
equivalence. -/
theorem exists_isEquivalence_linearFunctorsOn_of_section :
    ∃ x₀ : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) _⦋0⦌,
      IsMonoidalUnit q ((fibreSource hf.1 0).app _ x₀) ∧
        ∀ h : linearFunctorsOn p (toAlgebra q f) (toAlgebra q f) (fun _ => True) ≤
            linearFunctors p (toAlgebra q f) (toAlgebra q f),
          InfinityCat.IsEquivalence (Subcomplex.homOfLE h ≫
            linearFunctorsForget p (toAlgebra q f) (toAlgebra q f) ≫ SSet.evalAt _ x₀) := by
  have hM := isLeftTensored_leftModuleOfFunctor hp hq hf
  have := hM.isIsofibration.2.2.1
  obtain ⟨E⟩ := nonempty_tensors hM
  obtain ⟨x₀, Q, hQ, hx, hQe, hy, key⟩ := exists_comparison_of_section hp hq hf hz hzf E
  refine ⟨x₀, hx, fun h => ?_⟩
  let s := toAlgebra q f
  let M₀ := tensoredUnderlying p s
  let Lin := linearFunctorsOn p s s fun _ => True
  obtain ⟨Fr, hFr⟩ := exists_hom_linearFunctorsOn (P := fun _ => True) (z ▷ _ ≫ E.value) (by
    rw [Category.assoc, E.value_comp, whiskerRight_fst_assoc, hz.1]) fun m => ⟨by
      have h := hz.comp (E.isLinearFunctor hM m)
      rw [comp_lift_assoc, comp_const, Category.comp_id] at h
      rwa [lift_whiskerRight_assoc, Category.id_comp], trivial⟩
  have hLin : uncurry Lin.ι ≫ s = fst _ _ ≫ s :=
    uncurry_sections_comp (Subcomplex.homOfLE (inf_le_left.trans inf_le_left))
  generalize hev₀ : Subcomplex.homOfLE h ≫ linearFunctorsForget p s s ≫ SSet.evalAt _ x₀ = ev
  have hev : ev ≫ M₀.ι = lift (SSet.const x₀.1) (𝟙 _) ≫ uncurry Lin.ι := by
    rw [← hev₀, Category.assoc, Category.assoc, linearFunctorsForget_comp_evalAt,
      ← Subcomplex.homOfLE_ι h, uncurry_natural_left, lift_whiskerLeft_assoc, comp_lift_assoc,
      comp_const, Category.comp_id, Category.id_comp]
  have h₁ : InfinityCat.IsEquivalence (ev ≫ Fr) := by
    obtain ⟨η, η₀, η₁, hη, hηi⟩ := key (uncurry Lin.ι) hLin (fun G => by
      rw [← homVertexEquiv_symm_family Lin.ι G]
      exact (linearFunctorsOn_vertex G).1) ev hev
    refine (hQ.isEquivalence_linearRestriction hM hM hM hQe).of_areNaturallyEquivalent
      (AreNaturallyEquivalent.symm ?_)
    refine areNaturallyEquivalent_linearFunctorsOn hM hM.isCoCartesianFibration η ?_ ?_ hη
      fun m x => isInvertibleEdge_of_edge_eq rfl (hηi (m.1, x))
    · rw [η₀, Category.assoc, uncurry_natural_left, hFr, MonoidalCategory.tensorHom_def',
        Category.assoc]
    · rw [η₁, linearRestriction_ι, uncurry_natural_left, uncurry_pre, uncurry_eq, ← Category.assoc,
        ← whisker_exchange, Category.assoc]
  have h₂ : Fr ≫ ev = lift (SSet.const (hz.underlying.app _ x₀)) (𝟙 _) ≫ E.value₀ := by
    have h : Fr ≫ lift (SSet.const x₀.1) (𝟙 _) ≫ uncurry Lin.ι =
        lift (SSet.const x₀.1) (𝟙 _) ≫ uncurry (Fr ≫ Lin.ι) := by
      rw [uncurry_natural_left, lift_whiskerLeft_assoc, comp_lift_assoc, comp_const,
        Category.comp_id, Category.id_comp]
    rw [← cancel_mono M₀.ι, Category.assoc, Category.assoc, hev, E.value₀_ι, h, hFr,
      lift_whiskerRight_assoc, lift_whiskerRight_assoc, const_comp, const_comp]
    rfl
  exact (h₂ ▸ hy).of_two_out_of_six h₁

variable (hqc : ∀ T, IsMonoidalProduct q T → PreservesColimitsInEachVariable.{w} T)

include hqc

/-- **The linear endofunctors of `B` preserve small colimits**, if its tensor product preserves them
in each variable. -/
theorem preservesSmallColimits_underlying_of_section
    {G : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor q f}
    (hG : IsLinearFunctor p (toAlgebra q f) (toAlgebra q f) G) :
    SSet.PreservesSmallColimits.{w} hG.underlying := by
  have hM := isLeftTensored_leftModuleOfFunctor hp hq hf
  have := hM.isCoCartesianFibration.1
  obtain ⟨E⟩ := nonempty_tensors hM
  obtain ⟨T, hT⟩ := hq.exists_isMonoidalProduct
  obtain ⟨x₀, Q, hQ, -, hQe, -, key⟩ := exists_comparison_of_section hp hq hf hz hzf E
  let M₀ := tensoredUnderlying p (toAlgebra q f)
  let S : (M₀ : SSet.{u}) ⟶ deltaUnderlying 1 q := fibreSource hf.1 0
  have hS : InfinityCat.IsEquivalence S := isEquivalence_fibreSource_zero hp hq hf.1
  obtain ⟨_, _, -⟩ := id hS
  let x := hG.underlying.app _ x₀
  obtain ⟨η, η₀, η₁, hη, hηi⟩ := key (K := Δ[0]) (fst _ _ ≫ G) (by rw [Category.assoc, hG.1])
    (fun k => by rwa [lift_fst_assoc, Category.id_comp]) (SSet.const x) (by
      rw [lift_fst_assoc, const_comp, const_comp]
      rfl)
  have h₁ : AreNaturallyEquivalent (lift hz.underlying (SSet.const x) ≫ E.value₀)
      (hQ.underlying ≫ hG.underlying) := by
    refine areNaturallyEquivalent_lift_fibre
      (lift M₀.ι (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ▷ Δ[1] ≫ η) ?_ ?_ ?_
      (hηi.restrict _)
    · rw [ι₀_comp_assoc, η₀, Category.assoc, E.value₀_ι, lift_map_assoc, lift_whiskerRight_assoc,
        const_comp, SSet.const_app_vertex]
      rfl
    · rw [ι₁_comp_assoc, η₁, lift_whiskerRight_assoc, lift_fst_assoc]
      rfl
    · rw [Category.assoc, reassoc_of% hη, whiskerRight_fst_assoc, lift_fst_assoc, fibre_ι_comp,
        comp_const]
  have h₂ := areNaturallyEquivalent_lift_value₀ hp hf E hT hz.underlying (SSet.const x)
  rw [underlying_comp_source₀ hf hz hzf, const_comp] at h₂
  have hc := PresentableObj.preservesSmallColimits_comp hS.preservesSmallColimits
    ((hqc T hT).1 (S.app _ x))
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

/-- **The linear endofunctors of `B` that preserve small colimits are its objects**, if its tensor
product preserves them in each variable. -/
theorem exists_isEquivalence_cocontinuousLinearFunctors_of_section :
    ∃ (u₀ : (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) _⦋0⦌)
      (u : (deltaUnderlying 1 q : SSet.{u}) _⦋0⦌), IsMonoidalUnit q u ∧
        u.1 = (source q f).app _ u₀.1 ∧
          ∀ h : cocontinuousLinearFunctors.{w} p (toAlgebra q f) (toAlgebra q f) ≤
              linearFunctors p (toAlgebra q f) (toAlgebra q f),
            InfinityCat.IsEquivalence (Subcomplex.homOfLE h ≫
              linearFunctorsForget p (toAlgebra q f) (toAlgebra q f) ≫ SSet.evalAt _ u₀) := by
  obtain ⟨u₀, hu, h⟩ := exists_isEquivalence_linearFunctorsOn_of_section hp hq hf hz hzf
  refine ⟨u₀, _, hu, congrArg (fun φ => φ.app _ u₀) (fibreSource_ι hf.1 0), ?_⟩
  rw [cocontinuousLinearFunctors_eq, linearFunctorsOn_eq, show (fun F => IsLinearFunctor p _ _ F ∧
      ∃ h : IsLinearFunctor p (toAlgebra q f) (toAlgebra q f) F,
        SSet.PreservesSmallColimits.{w} h.underlying) = fun F => IsLinearFunctor p _ _ F ∧ True from
    funext fun F => propext (and_congr_right fun h => ⟨fun _ => trivial, fun _ =>
      ⟨h, preservesSmallColimits_underlying_of_section hp hq hf hz hzf hqc h⟩⟩),
    ← linearFunctorsOn_eq]
  exact h

end FurtherTheory.UnitValue
