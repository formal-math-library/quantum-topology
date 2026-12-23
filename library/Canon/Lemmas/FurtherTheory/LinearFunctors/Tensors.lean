import Canon.Lemmas.FurtherTheory.LinearFunctors.Entries
import Canon.Lemmas.FurtherTheory.ModuleAlong.ActionFormula
import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitAction

/-!
# Tensor products as linear functors of the scalar

Let `M` be tensored over the monoidal infinity-category `A`.  The tensor products `a ⊗ m` are a
family of linear functors of `a`, out of `A` as a module over itself, indexed by the objects `m` of
`M`.  A linear functor `G` out of `A` is determined by its value at an object: `G (a ⊗ u)` is
`a ⊗ G u`.

## Main definitions and results

* `FurtherTheory.UnitValue.Tensors`, `FurtherTheory.UnitValue.nonempty_tensors`
* `FurtherTheory.UnitValue.Tensors.value`: the tensor products.
* `FurtherTheory.UnitValue.Tensors.isLinearFunctor`
* `FurtherTheory.UnitValue.exists_comparison`: linear functors and tensor products.
* `FurtherTheory.UnitValue.Tensors.areNaturallyEquivalent_value`: the tensor products are given by
  the action.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat InfinityCat.SectionKan leftModuleOfFunctor
open InfinityCat.HomInitial (endMap)
open MonoidalClosed (uncurry curry)

namespace FurtherTheory.UnitValue

variable {A M K : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A}

/-- The arrow of an object of `A` over itself lies over a marked arrow. -/
theorem arrow_map : arrow p (𝟙 A) ≫ (ihom (Δ[1] : SSet.{u})).map p =
    (toAlgebra p (𝟙 A) ≫ p) ≫ NDelta.markedArrow.{u} := by
  have h : pullback.snd (𝟙 A) (selfTensored.toOperad p) ≫ selfTensored.toOperad p =
      toAlgebra p (𝟙 A) := pullback.condition.symm.trans (Category.comp_id _)
  rw [arrow, Category.assoc, selfTensored.ι_map, selfTensored.toBase, ← h]
  simp only [Category.assoc]

/-- The end of the arrow of an object of `A` over itself. -/
theorem arrow_one : arrow p (𝟙 A) ≫ arrowEnd A 1 = toAlgebra p (𝟙 A) :=
  (Category.assoc _ _ _).trans (pullback.condition.symm.trans (Category.comp_id _))

variable (p r) in
/-- The tensors of the objects of `A`, as a module over itself, with those of `M`. -/
structure Tensors extends Entries p r where
  /-- The pairs of scalars and an entry. -/
  start : leftModuleOfFunctor p (𝟙 A) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶ shift p r
  start_scalars : start ≫ scalars ≫ pullback.fst _ _ = fst _ _ ≫ source p (𝟙 A)
  start_snd : start ≫ pullback.snd _ _ = fst _ _ ≫ toAlgebra p (𝟙 A) ≫ p
  start_last : AreNaturallyEquivalent (start ≫ last) (snd _ _)
  /-- The action of the last scalar. -/
  act : Δ[1] ⊗ (leftModuleOfFunctor p (𝟙 A) ⊗ (tensoredUnderlying p r : SSet.{u})) ⟶ M
  act_zero : endMap 0 _ ≫ act = start ≫ pullback.fst _ _
  act_comp : act ≫ r = Δ[1] ◁ fst _ _ ≫ uncurry (arrow p (𝟙 A))
  isCoCartesianEdge_act : ∀ k, IsCoCartesianEdge (r ≫ p)
    (SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const k) ≫ act))

/-- A tensored infinity-category has tensor products. -/
theorem nonempty_tensors (hM : IsLeftTensored p r) : Nonempty (Tensors p r) := by
  obtain ⟨E⟩ := nonempty_entries hM
  obtain ⟨B, l, h₁, h₂, h₃, h₄, h₅, h₆⟩ := E.exists_tensors hM (arrow p (𝟙 A))
    (toAlgebra p (𝟙 A) ≫ p) arrow_map fun z => selfTensored.isCoCartesianEdge_vertex _
  exact ⟨⟨E, B, h₁, h₂, h₃, l, h₄, h₅, h₆⟩⟩

namespace Tensors

/-- The tensor product of an object of `A`, as a module over itself, with one of `M`. -/
noncomputable def value (E : Tensors p r) :
    leftModuleOfFunctor p (𝟙 A) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶ M :=
  endMap 1 _ ≫ E.act

/-- The tensor products lie over the scalars. -/
theorem value_comp (E : Tensors p r) : E.value ≫ r = fst _ _ ≫ toAlgebra p (𝟙 A) := by
  rw [value, Category.assoc, E.act_comp, ← arrow_one, ← InfinityCat.lift_const_uncurry]
  rfl

end Tensors

/-- A family of linear functors out of `A` over itself, after the tensor product with `u₀`, gives
the tensor products with its values at `u₀`. -/
theorem exists_comparison (hM : IsLeftTensored p r) (F : Tensors p (toAlgebra p (𝟙 A)))
    (E : Tensors p r) (u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌)
    (G : leftModuleOfFunctor p (𝟙 A) ⊗ K ⟶ M) (hG : G ≫ r = fst _ _ ≫ toAlgebra p (𝟙 A))
    (hGl : ∀ k : K _⦋0⦌, IsLinearFunctor p (toAlgebra p (𝟙 A)) r (lift (𝟙 _) (SSet.const k) ≫ G))
    (v : K ⟶ (tensoredUnderlying p r : SSet.{u}))
    (hv : v ≫ (tensoredUnderlying p r).ι = lift (SSet.const u₀.1) (𝟙 K) ≫ G) :
    ∃ η : (leftModuleOfFunctor p (𝟙 A) ⊗ K) ⊗ Δ[1] ⟶ M,
      ι₀ ≫ η = _ ◁ v ≫ E.value ∧
      ι₁ ≫ η = (lift (𝟙 _) (SSet.const u₀) ≫ F.value) ▷ K ≫ G ∧
      η ≫ r = fst _ _ ≫ fst _ _ ≫ toAlgebra p (𝟙 A) ∧ IsInvertibleTransformation η := by
  obtain ⟨_, _, _, -⟩ := id hM.isIsofibration
  have hq := hM.isCoCartesianFibration
  have := hq.1
  let U : SSet.{u} := leftModuleOfFunctor p (𝟙 A)
  let t : U ⟶ A := toAlgebra p (𝟙 A)
  let U₀ := tensoredUnderlying p t
  let M₀ := tensoredUnderlying p r
  have : Quasicategory (M₀ : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨c, hc, hcf, hcs⟩ : ∃ c : U ⟶ U ⊗ (U₀ : SSet.{u}), lift (𝟙 U) (SSet.const u₀) = c ∧
      c ≫ fst _ _ = 𝟙 U ∧ c ≫ snd _ _ = SSet.const u₀ := ⟨_, rfl, lift_fst _ _, lift_snd _ _⟩
  let l : Δ[1] ⊗ (U ⊗ K) ⟶ M := Δ[1] ◁ (U ◁ v) ≫ E.act
  let l' : Δ[1] ⊗ (U ⊗ K) ⟶ M :=
    lift (Δ[1] ◁ (fst U K ≫ c) ≫ F.act) (snd _ _ ≫ snd _ _) ≫ G
  have hl : l ≫ r = Δ[1] ◁ fst _ _ ≫ uncurry (arrow p (𝟙 A)) := by
    rw [Category.assoc, E.act_comp, ← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_fst]
  have hl' : l' ≫ r = Δ[1] ◁ fst _ _ ≫ uncurry (arrow p (𝟙 A)) := by
    rw [Category.assoc, hG, lift_fst_assoc, Category.assoc, F.act_comp,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, hcf, Category.comp_id]
  have hend : ∀ i, endMap i (U ⊗ K) ≫ l' =
      lift (fst U K ≫ c ≫ endMap i _ ≫ F.act) (snd U K) ≫ G := fun i => by
    have h : endMap i (U ⊗ K) ≫ snd _ _ = 𝟙 _ := lift_snd _ _
    rw [comp_lift_assoc, ← Category.assoc (endMap i _), endMap_comp, reassoc_of% h]
    simp only [Category.assoc]
  have hcon : ∀ (x : Δ[1] ⟶ U) (k : K _⦋0⦌), lift x (SSet.const k) ≫ G =
      x ≫ lift (𝟙 U) (SSet.const k) ≫ G := fun x k => by
    rw [← Category.assoc, comp_lift, Category.comp_id, comp_const]
  let B : U ⊗ K ⟶ shift p r := U ◁ v ≫ E.start
  have hB : B ≫ pullback.fst _ _ = endMap 0 _ ≫ l := by
    rw [Category.assoc, ← E.act_zero, ← reassoc_of% endMap_comp]
  have hBs : B ≫ pullback.snd _ _ = fst _ _ ≫ t ≫ p := by
    rw [Category.assoc, E.start_snd, whiskerLeft_fst_assoc]
  let B' : U ⊗ K ⟶ shift p r := pullback.lift (endMap 0 _ ≫ l') (fst _ _ ≫ t ≫ p) (by
    rw [Category.assoc, reassoc_of% hl', ← reassoc_of% hl, ← reassoc_of% hB, pullback.condition,
      reassoc_of% hBs]
    simp only [Category.assoc])
  have hB' : B' ≫ pullback.fst _ _ = endMap 0 _ ≫ l' := pullback.lift_fst _ _ _
  have hB's : B' ≫ pullback.snd _ _ = fst _ _ ≫ t ≫ p := pullback.lift_snd _ _ _
  -- the last entries
  let e : (U ⊗ K) ⊗ Δ[1] ⟶ M :=
    lift ((fst _ _ ≫ c ≫ F.start) ▷ Δ[1] ≫ F.transport) (fst _ _ ≫ snd _ _) ≫ G
  let G₀ : (U₀ : SSet.{u}) ⊗ K ⟶ (M₀ : SSet.{u}) := Subcomplex.lift (U₀.ι ▷ K ≫ G)
    (range_le_fibre (r ≫ p) _ _ (by
      rw [Category.assoc, reassoc_of% hG, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  have hG₀ : G₀ ≫ M₀.ι = U₀.ι ▷ K ≫ G := Subcomplex.lift_ι _ _
  let m : U ⊗ K ⟶ (M₀ : SSet.{u}) := lift (fst _ _ ≫ c ≫ F.start ≫ F.last) (snd _ _) ≫ G₀
  have h₁ : AreNaturallyEquivalent (B' ≫ E.last) m := by
    refine E.areNaturallyEquivalent_last hq B' e ?_ ?_ ?_ fun z => ?_
    · rw [Category.assoc, reassoc_of% hG, lift_fst_assoc, Category.assoc, F.transport_comp,
        E.transport_comp]
      refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)).trans (Category.assoc _ _ _)
      rw [← comp_whiskerRight, ← comp_whiskerRight, hB's]
      simp only [Category.assoc]
      rw [F.start_snd, reassoc_of% hcf]
    · rw [hB', hend, comp_lift_assoc, ι₀_comp_assoc, F.transport_zero, ι₀_fst_assoc, F.act_zero]
      simp only [Category.assoc]
    · rw [Category.assoc, hG₀, lift_whiskerRight_assoc, comp_lift_assoc, ι₁_comp_assoc,
        F.transport_one, ι₁_fst_assoc]
      simp only [Category.assoc]
      rfl
    · rw [comp_lift_assoc, ← Category.assoc _ (fst _ _) (snd _ _), lift_fst, const_comp, hcon,
        SSet.yonedaEquiv_comp, lift_whiskerRight_assoc, const_comp]
      exact (hGl z.2).2 _ (F.isCoCartesianEdge _)
  have h₂ : AreNaturallyEquivalent m (snd _ _ ≫ v) := by
    have h := ((F.start_last.comp_left (fst U K ≫ c)).lift_left (snd U K)).comp_right G₀
    have e₁ : lift ((fst U K ≫ c) ≫ snd _ _) (snd U K) ≫ G₀ = snd _ _ ≫ v := by
      have hv' : v ≫ M₀.ι = lift (SSet.const u₀.1) (𝟙 K) ≫ G := hv
      rw [← cancel_mono M₀.ι, Category.assoc, Category.assoc, hG₀, Category.assoc, hv', hcs,
        comp_const, lift_whiskerRight_assoc, const_comp, ← Category.assoc (snd _ _), comp_lift,
        comp_const, Category.comp_id]
      rfl
    rw [e₁] at h
    simpa only [Category.assoc] using h
  have h₃ : AreNaturallyEquivalent (B ≫ E.last) (snd _ _ ≫ v) := by
    have h := E.start_last.comp_left (U ◁ v)
    rw [whiskerLeft_snd] at h
    simpa only [B, Category.assoc] using h
  obtain ⟨η, η₀, η₁, hη, hηi⟩ := E.exists_vertical (l := l) (l' := l') (hl'.trans hl.symm)
    (fun z => ((hM.isCoCartesianEdge_iff _).1 (by
      rw [lift_whiskerLeft_assoc, const_comp]
      exact E.isCoCartesianEdge_act _)).1)
    (fun z => ((hM.isCoCartesianEdge_iff _).1 (by
      rw [comp_lift_assoc, ← Category.assoc _ (snd _ _) (snd _ _), lift_snd, const_comp, hcon,
        SSet.yonedaEquiv_comp, lift_whiskerLeft_assoc, const_comp]
      exact (hGl z.2).2 _ (F.isCoCartesianEdge_act _))).1)
    hB hB' (hB's.trans hBs.symm) (h₃.trans (h₁.trans h₂).symm)
  refine ⟨η, η₀.trans ?_, η₁.trans ?_, hη.trans ?_, hηi⟩
  · rw [reassoc_of% endMap_comp]
    rfl
  · rw [hend, ← hc]
    refine congrArg (· ≫ G) ?_
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, whiskerRight_fst]
      rfl
    · rw [lift_snd, whiskerRight_snd]
  · rw [hl, ← arrow_one, ← InfinityCat.lift_const_uncurry]
    rfl

/-- The identity is a monoidal functor. -/
theorem isMonoidalFunctor_id (p : A ⟶ NDelta.{u} 1) : IsMonoidalFunctor p p (𝟙 A) :=
  ⟨Category.id_comp p, fun _ he => he⟩

namespace Tensors

variable (E : Tensors p r)

/-- The tensor products with an object form a linear functor. -/
theorem isLinearFunctor (hM : IsLeftTensored p r)
    (m : (tensoredUnderlying p r : SSet.{u}) _⦋0⦌) :
    IsLinearFunctor p (toAlgebra p (𝟙 A)) r (lift (𝟙 _) (SSet.const m) ≫ E.value) := by
  have hp := hM.isDeltaMonoidal.isCoCartesianFibration
  have hid := isMonoidalFunctor_id p
  have := (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hM.isDeltaMonoidal
    hM.isDeltaMonoidal hid).isIsofibration.1
  refine ⟨by rw [Category.assoc, E.value_comp, lift_fst_assoc, Category.id_comp], fun e he => ?_⟩
  refine (congrArg (fun z => IsCoCartesianEdge (r ≫ p) (E.value.app _ (e, z)))
    (const_app_one m e)).mpr ?_
  exact E.isCoCartesianEdge_tensors hM E.start_scalars E.start_last E.act_zero
    E.isCoCartesianEdge_act ((hid.isCoCartesianEdge_module_iff hp hp e).1 he).2 m

/-- On underlying infinity-categories the tensor products are given by the action. -/
theorem areNaturallyEquivalent_value (hM : IsLeftTensored p r)
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p r : SSet.{u}) ⟶
      (tensoredUnderlying p r : SSet.{u})} (hT : IsActionFunctor p r T)
    {V : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) ⊗
      (tensoredUnderlying p r : SSet.{u}) ⟶ (tensoredUnderlying p r : SSet.{u})}
    (hV : V ≫ (tensoredUnderlying p r).ι =
      (tensoredUnderlying p (toAlgebra p (𝟙 A))).ι ▷ _ ≫ E.value) :
    AreNaturallyEquivalent V
      (ModuleAlong.fibreSource (isMonoidalFunctor_id p).1 0 ▷ _ ≫ T) := by
  obtain ⟨F, D, hF, hD, hDT⟩ := hT
  have hq := hM.isCoCartesianFibration
  have := hq.1
  let U₀ := tensoredUnderlying p (toAlgebra p (𝟙 A))
  let M₀ := tensoredUnderlying p r
  let d : (U₀ : SSet.{u}) ⊗ (M₀ : SSet.{u}) ⟶ shift p r := U₀.ι ▷ _ ≫ E.start
  have hd : d ≫ pullback.snd _ _ = SSet.const (NDelta.pt fun _ => ⦋0⦌) := by
    rw [Category.assoc, E.start_snd, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]
  let a : (U₀ : SSet.{u}) ⊗ (M₀ : SSet.{u}) ⟶ fibre (r ≫ p) (NDelta.pt fun _ => ⦋1⦌) :=
    Subcomplex.lift (d ≫ pullback.fst _ _) (range_le_fibre (r ≫ p) _ _ (by
      rw [Category.assoc, pullback.condition, reassoc_of% hd, const_comp]
      exact congrArg SSet.const (LanglandsTheory.RankOne.addMarked_app_pt 0)))
  have ha : a ≫ (fibre (r ≫ p) _).ι = d ≫ pullback.fst _ _ := Subcomplex.lift_ι _ _
  have h₁ : AreNaturallyEquivalent (a ≫ F) (snd _ _) := by
    have e : (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
      ext i : 3
      fin_cases i
      rfl
    rw [e] at hF
    have h := UnitBar.areNaturallyEquivalent_lastVertex hq E.transport_comp
      E.isCoCartesianEdge E.transport_zero E.transport_one hd ha hF
    have h' := E.start_last.comp_left (U₀.ι ▷ (M₀ : SSet.{u}))
    rw [whiskerRight_snd, ← Category.assoc] at h'
    exact h.trans h'
  have h₂ : AreNaturallyEquivalent (a ≫ D) V := by
    let l : Δ[1] ⊗ ((U₀ : SSet.{u}) ⊗ (M₀ : SSet.{u})) ⟶ M :=
      Δ[1] ◁ (U₀.ι ▷ (M₀ : SSet.{u})) ≫ E.act
    refine UnitBar.areNaturallyEquivalent_end hq hD (G := lift (snd _ _) (fst _ _) ≫ l)
      ⟨?_, fun z => ?_⟩ ?_ ?_
    · have e : (lift (snd _ _) (fst _ _) : ((U₀ : SSet.{u}) ⊗ (M₀ : SSet.{u})) ⊗ Δ[1] ⟶ _) ≫
          Δ[1] ◁ (U₀.ι ▷ (M₀ : SSet.{u})) ≫ Δ[1] ◁ fst _ _ =
          lift (snd _ _) (fst _ _ ≫ fst _ _) ≫ Δ[1] ◁ U₀.ι := by
        ext d x <;> rfl
      have e' : U₀.ι ≫ arrow p (𝟙 A) ≫ (ihom (Δ[1] : SSet.{u})).map p =
          SSet.const (NDelta.markedArrow.{u}.app _ (NDelta.pt fun _ => ⦋0⦌)) := by
        rw [arrow_map, ← Category.assoc, fibre_ι_comp, const_comp]
      simp only [l, Category.assoc]
      rw [reassoc_of% E.act_comp, reassoc_of% e, ← MonoidalClosed.uncurry_natural_right,
        ← MonoidalClosed.uncurry_natural_left, e', uncurry_const, lift_fst_assoc]
      exact congrArg (snd _ Δ[1] ≫ SSet.yonedaEquiv.symm ·) ((ihomEdge_markedArrow _).trans rfl)
    · rw [comp_lift_assoc, lift_snd, lift_fst, lift_whiskerLeft_assoc, const_comp]
      exact E.isCoCartesianEdge_act _
    · rw [ha]
      refine (Eq.trans ?_ (congrArg (U₀.ι ▷ _ ≫ ·) E.act_zero)).trans (Category.assoc _ _ _).symm
      ext d x
      rfl
    · refine Eq.trans ?_ hV.symm
      ext d x
      rfl
  have h₃ : a ≫ fibreMap r rfl (NDelta.pt fun _ => ⦋1⦌) =
      fst _ _ ≫ ModuleAlong.fibreSource (isMonoidalFunctor_id p).1 0 := by
    refine (cancel_mono (fibre p _).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (fst _ _ ≫ ·)
      (ModuleAlong.fibreSource_ι (isMonoidalFunctor_id p).1 0))).symm
    rw [← Category.assoc, ha, Category.assoc, ← E.scalars_fst]
    refine (Category.assoc _ _ _).trans ((congrArg (U₀.ι ▷ _ ≫ ·) E.start_scalars).trans ?_)
    ext d x
    rfl
  have h₄ := hDT.comp_left a
  have h₅ := (Operators.areNaturallyEquivalent_lift (areNaturallyEquivalent_refl
    (fst _ _ ≫ ModuleAlong.fibreSource (isMonoidalFunctor_id p).1 0)) h₁).comp_right T
  refine h₂.symm.trans (h₄.trans ?_)
  refine Eq.mp (congrArg (AreNaturallyEquivalent · _) ?_) h₅
  rw [← h₃]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) (comp_lift _ _ _))).symm

end Tensors

end FurtherTheory.UnitValue
