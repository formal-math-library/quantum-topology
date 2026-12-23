import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionSpace
import Canon.Lemmas.LanglandsSpectral.HK.Family.OperationValues

/-!
# The fibres of the space over the stages

Over an operation other than the long one and the insertion the space over the stages has the
points of the given spaces; over the long one those along the map that drops the position.

## Main results

* `LanglandsTheory.InsertionData.SingleInsertion.isIso_fibreToPoints`
* `LanglandsTheory.InsertionData.SingleInsertion.isIso_fibreFromForget_long`,
  `LanglandsTheory.InsertionData.SingleInsertion.isIso_fibreFromForget`
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsSpectral

noncomputable section

namespace LanglandsTheory

section Extension

variable {P S V T : SSet.{w}} {q : P ⟶ S} {Z : Set (S _⦋0⦌)} {f : V ⟶ P}

/-- Maps to the extension with the same simplices and parts are equal. -/
theorem sieveExtension.hom_ext {k k' : T ⟶ sieveExtension q Z f}
    (h : k ≫ sieveExtension.toBase q Z f = k' ≫ sieveExtension.toBase q Z f)
    (h' : ∀ e t (ht : t ∈ (sievePart q Z (k ≫ sieveExtension.toBase q Z f)).obj e)
      (ht' : t ∈ (sievePart q Z (k' ≫ sieveExtension.toBase q Z f)).obj e),
      (sieveExtension.part k).app e ⟨t, ht⟩ = (sieveExtension.part k').app e ⟨t, ht'⟩) :
    k = k' :=
  (sieveExtension.lift_part k).symm.trans
    ((sieveExtension.lift_congr _ _ h h').trans (sieveExtension.lift_part k'))

/-- The part of a lift is the given one. -/
theorem sieveExtension.part_lift (a : T ⟶ P) (r : (sievePart q Z a : SSet.{w}) ⟶ V)
    (hr : r ≫ f = (sievePart q Z a).ι ≫ a) {d : SimplexCategoryᵒᵖ} (t : T.obj d)
    (ht : t ∈ (sievePart q Z (lift a r hr ≫ sieveExtension.toBase q Z f)).obj d)
    (ht' : t ∈ (sievePart q Z a).obj d) :
    (sieveExtension.part (lift a r hr)).app d ⟨t, ht⟩ = r.app d ⟨t, ht'⟩ := by
  refine congrArg (r.app d) (Subtype.ext ?_)
  exact Equiv.apply_symm_apply SSet.yonedaEquiv t

/-- The part of a composite is that of the image. -/
theorem sieveExtension.part_app_comp {T' : SSet.{w}} {g : T' ⟶ T}
    {k : T ⟶ sieveExtension q Z f} {k' : T' ⟶ sieveExtension q Z f} (h : g ≫ k = k')
    {d : SimplexCategoryᵒᵖ} (y : T'.obj d) (hy : g.app d y ∈ (sievePart q Z (k ≫ toBase q Z f)).obj d)
    (hy' : y ∈ (sievePart q Z (k' ≫ toBase q Z f)).obj d) :
    (part k).app d ⟨g.app d y, hy⟩ = (part k').app d ⟨y, hy'⟩ := by
  subst h
  rfl

end Extension

/-- A constant map at an object followed by a functor. -/
theorem const_nerveMap {C C' : Type w} [Category.{0} C] [Category.{0} C'] (F : C ⥤ C') (x : C)
    (K : SSet.{w}) : (SSet.const (nerveEquiv.symm x) : K ⟶ nerve C) ≫ nerveMap F =
      SSet.const (nerveEquiv.symm (F.obj x)) :=
  (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

namespace InsertionData.SingleInsertion

open InsertionStage

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {D : InsertionData π}
  (I : SingleInsertion D) {B W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  (hW : leftFibrations (lift ω β)) (u : D.forgetPoints ω ⟶ W)
  (hu : u ≫ ω = pullback.fst _ _ ≫ nerveMap (D.AvoidsInsertion.ι ⋙ D.toBaseOperation))
  (hub : u ≫ β = pullback.snd _ _ ≫ β)

/-- The points of a fibre over the stages as points of the given spaces. -/
def fibreToPoints (ρ : Operation D.positions) :
    operationPoints (I.toStages hW u hu hub) ρ ⟶ operationPoints ω (D.toBaseOperation.obj ρ) :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ I.toPoints hW u hu hub) (by
    rw [Category.assoc, I.toPoints_ω, ← pullback.condition_assoc]
    exact congrArg (pullback.fst _ _ ≫ ·) (const_nerveMap _ _ _).symm)

/-- Points over operations outside the region have nothing over it. -/
theorem notMem_region {T : SSet.{w}} {a : T ⟶ stagePoints (D := D) ω} {ρ : Operation D.positions}
    (ha : a ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm ρ)) (hρ₁ : ρ ≠ I.longOperation)
    (hρ₂ : ρ ≠ I.insertOperation) {d : SimplexCategoryᵒᵖ} {t : T.obj d}
    (ht : t ∈ (sievePart (stagePointsBase ω β) (I.region B) a).obj d) : False := by
  have h := ht (SimplexCategory.const ⦋0⦌ d.unop 0)
  replace h : ((a ≫ pullback.fst (nerveMap D.toBaseOperation) ω).app d t).obj 0 =
      I.longOperation ∨
    ((a ≫ pullback.fst (nerveMap D.toBaseOperation) ω).app d t).obj 0 = I.insertOperation := h
  rw [ha] at h
  exact h.elim hρ₁ hρ₂

/-- The map of a fibre to the simplices under it. -/
theorem snd_toBase_fst (ρ : Operation D.positions) :
    (pullback.snd _ _ ≫ sieveExtension.toBase _ _ _ :
      operationPoints (I.toStages hW u hu hub) ρ ⟶ stagePoints (D := D) ω) ≫ pullback.fst _ _ =
      SSet.const (nerveEquiv.symm ρ) :=
  (Category.assoc _ _ _).trans (pullback.condition.symm.trans (SSet.comp_const _ _))

/-- **Outside the region the fibres are those of the given spaces.** -/
theorem isIso_fibreToPoints {ρ : Operation D.positions} (hρ₁ : ρ ≠ I.longOperation)
    (hρ₂ : ρ ≠ I.insertOperation) : IsIso (I.fibreToPoints hW u hu hub ρ) := by
  let a : operationPoints ω (D.toBaseOperation.obj ρ) ⟶ stagePoints (D := D) ω :=
    pullback.lift (SSet.const (nerveEquiv.symm ρ)) (pullback.snd _ _) (by
      exact (const_nerveMap _ _ _).trans
        ((SSet.comp_const _ _).symm.trans pullback.condition))
  have ha : a ≫ pullback.fst _ _ = SSet.const (nerveEquiv.symm ρ) := pullback.lift_fst _ _ _
  let r : (sievePart (stagePointsBase ω β) (I.region B) a : SSet.{w}) ⟶ I.dropFibre ω ⊗ Δ[1] :=
    { app := fun d => ↾fun t => (I.notMem_region ha hρ₁ hρ₂ t.2).elim
      naturality := fun d d' φ => ConcreteCategory.hom_ext _ _ fun t =>
        (I.notMem_region ha hρ₁ hρ₂ t.2).elim }
  have hr : r ≫ I.regionMap hW u hu hub =
      (sievePart (stagePointsBase ω β) (I.region B) a).ι ≫ a :=
    SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t =>
      (I.notMem_region ha hρ₁ hρ₂ t.2).elim
  let g : operationPoints ω (D.toBaseOperation.obj ρ) ⟶
      operationPoints (I.toStages hW u hu hub) ρ :=
    pullback.lift (pullback.fst _ _) (sieveExtension.lift a r hr) (by
      exact (SSet.comp_const _ _).trans (ha.symm.trans ((congrArg (· ≫ pullback.fst _ _)
        (sieveExtension.lift_toBase a r hr)).symm.trans (Category.assoc _ _ _))))
  have hg : g ≫ pullback.snd _ _ = sieveExtension.lift a r hr := pullback.lift_snd _ _ _
  have hga : (g ≫ pullback.snd _ _) ≫ sieveExtension.toBase _ _ _ = a :=
    (congrArg (· ≫ _) hg).trans (sieveExtension.lift_toBase a r hr)
  refine ⟨g, ?_, ?_⟩
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) hg) ?_)
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine sieveExtension.hom_ext ?_ fun e t ht ht' =>
      (I.notMem_region (I.snd_toBase_fst hW u hu hub ρ) hρ₁ hρ₂ ht').elim
    refine (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (sieveExtension.lift_toBase a r hr)).trans ?_)
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ha).trans
        ((SSet.comp_const _ _).trans (I.snd_toBase_fst hW u hu hub ρ).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm))
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans ?_)
    exact (congrArg (· ≫ _) hga).trans (pullback.lift_snd _ _ _)

/-- The points of a fibre along the map that drops the position, over the stages. -/
def fibreFromForget (a : D.AvoidsInsertion.FullSubcategory) :
    operationPoints ω (D.toForgetOperation.obj a) ⟶
      operationPoints (I.toStages hW u hu hub) a.obj :=
  pullback.lift (pullback.fst _ _)
    (pullback.lift (SSet.const (nerveEquiv.symm a)) (pullback.snd _ _) (by
        exact (const_nerveMap _ _ _).trans
          ((SSet.comp_const _ _).symm.trans pullback.condition)) ≫ I.fromForget hW u hu hub) (by
      rw [Category.assoc, I.fromForget_toStages, pullback.lift_fst_assoc]
      exact (SSet.comp_const _ _).trans (const_nerveMap D.AvoidsInsertion.ι a _).symm)

/-- Its point of the given spaces. -/
theorem fibreFromForget_fibreToPoints_snd (a : D.AvoidsInsertion.FullSubcategory) :
    (I.fibreFromForget hW u hu hub a ≫ I.fibreToPoints hW u hu hub a.obj) ≫ pullback.snd _ _ =
      pullback.lift (SSet.const (nerveEquiv.symm a)) (pullback.snd _ _) (by
        exact (const_nerveMap _ _ _).trans
          ((SSet.comp_const _ _).symm.trans pullback.condition)) ≫ u := by
  rw [Category.assoc, fibreToPoints, pullback.lift_snd, fibreFromForget, pullback.lift_snd_assoc,
    Category.assoc, I.fromForget_toPoints]

/-- **Over an operation between equal stages the fibre is that of the given spaces.** -/
theorem isIso_fibreFromForget {a : D.AvoidsInsertion.FullSubcategory} (ha : a.obj.src = a.obj.tgt)
    (he : D.toForgetOperation.obj a = D.toBaseOperation.obj a.obj)
    (hu' : ∀ (d : SimplexCategoryᵒᵖ) (z : (D.forgetPoints ω).obj d),
      (∀ k, (((pullback.fst _ _ : D.forgetPoints ω ⟶ _).app d z).obj k).obj.src =
        (((pullback.fst _ _ : D.forgetPoints ω ⟶ _).app d z).obj k).obj.tgt) →
      u.app d z = (pullback.snd _ _ : D.forgetPoints ω ⟶ W).app d z) :
    IsIso (I.fibreFromForget hW u hu hub a) := by
  have hne : ∀ ρ : Operation D.positions, ρ.src = lower false → ρ.tgt ≠ lower false →
      a.obj ≠ ρ := by
    rintro ρ h₁ h₂ rfl
    exact h₂ (ha.symm.trans h₁)
  have := I.isIso_fibreToPoints hW u hu hub (hne I.longOperation rfl nofun)
    (hne I.insertOperation rfl nofun)
  have key : ∀ (o : Operation π) (_ : D.toForgetOperation.obj a = o)
      (g : operationPoints ω (D.toForgetOperation.obj a) ⟶ operationPoints ω o),
      g ≫ pullback.snd _ _ = pullback.snd _ _ → IsIso g := by
    rintro o rfl g hg
    obtain rfl : g = 𝟙 _ := pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
      (hg.trans (Category.id_comp _).symm)
    infer_instance
  have := key _ he (I.fibreFromForget hW u hu hub a ≫ I.fibreToPoints hW u hu hub a.obj) (by
    rw [fibreFromForget_fibreToPoints_snd]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    have hfst := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst
      (f := nerveMap D.toForgetOperation) (g := ω)
      (SSet.const (nerveEquiv.symm a) : operationPoints ω (D.toForgetOperation.obj a) ⟶ _)
      (pullback.snd _ _) (by
        exact (const_nerveMap _ _ _).trans
          ((SSet.comp_const _ _).symm.trans pullback.condition))) d) y
    refine (hu' d _ fun k => ?_).trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.lift_snd (f := nerveMap D.toForgetOperation) (g := ω) _ _ _) d) y)
    exact (congrArg (fun c : ComposableArrows D.AvoidsInsertion.FullSubcategory _ =>
      (c.obj k).obj.src = (c.obj k).obj.tgt) hfst).mpr ha)
  exact IsIso.of_isIso_comp_right _ (I.fibreToPoints hW u hu hub a.obj)

/-- **Over the long operation the fibre is that along the map that drops the position.** -/
theorem isIso_fibreFromForget_long :
    IsIso (I.fibreFromForget hW u hu hub I.longAvoiding) := by
  let k : operationPoints (I.toStages hW u hu hub) I.longOperation ⟶
      I.insertionSpace hW u hu hub := pullback.snd _ _
  have hk : ∀ d (z : (operationPoints (I.toStages hW u hu hub) I.longOperation).obj d),
      z ∈ (sievePart (stagePointsBase ω β) (I.region B)
        (k ≫ sieveExtension.toBase _ _ _)).obj d := fun d z (ε : ⦋0⦌ ⟶ d.unop) => by
    refine Or.inl ?_
    have h := congrArg (fun c : ComposableArrows (Operation D.positions) _ =>
      c.obj (ε.toOrderHom 0)) (ConcreteCategory.congr_hom (NatTrans.congr_app
        (I.snd_toBase_fst hW u hu hub I.longOperation) d) z)
    exact h
  let r := Subcomplex.lift (𝟙 (operationPoints (I.toStages hW u hu hub) I.longOperation))
    (fun d z _ => hk d z) ≫ sieveExtension.part k
  have hr : r ≫ I.regionMap hW u hu hub = k ≫ sieveExtension.toBase _ _ _ :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sieveExtension.part_comp k)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans (Category.id_comp _))))
  have hr₂ : r = (r ≫ fst _ _) ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id]
    rw [Category.assoc, SSet.ι₀_snd, SSet.comp_const]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
      SSet.stdSimplex.ext _ _ fun i => ?_
    have h := congrArg (· ≫ pullback.fst (nerveMap D.toBaseOperation) ω) hr
    simp only [Category.assoc, regionMap, pullback.lift_fst] at h
    have h' := congrArg (fun c : ComposableArrows (Operation D.positions) _ => c.obj i)
      (ConcreteCategory.congr_hom (NatTrans.congr_app
        (h.trans ((Category.assoc _ _ _).symm.trans
          (I.snd_toBase_fst hW u hu hub I.longOperation))) d) z)
    replace h' : (ComposableArrows.mk₁ I.longToInsert).obj
        (SSet.stdSimplex.asOrderHom ((r ≫ snd _ _).app d z) i) = I.longOperation := h'
    revert h'
    change (ComposableArrows.mk₁ I.longToInsert).obj _ = _ →
      SSet.stdSimplex.asOrderHom ((r ≫ snd _ _).app d z) i = (0 : Fin 2)
    generalize SSet.stdSimplex.asOrderHom ((r ≫ snd _ _).app d z) i = x
    fin_cases x
    · exact fun _ => rfl
    · exact fun e => absurd (congrArg Operation.tgt e) nofun
  have hg : ∀ d (y : (I.dropFibre ω).obj d), (I.dropInclusion : I.dropFibre ω ⟶ _).app d y ∈
      (sievePart (stagePointsBase ω β) (I.region B) (forgetStagePoints u hu)).obj d :=
    fun d y (ε : ⦋0⦌ ⟶ d.unop) => by
      refine Or.inl ?_
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app ((Category.assoc _ _ _).trans
        ((congrArg (I.dropInclusion ≫ ·) (pullback.lift_fst _ _ _ :
          forgetStagePoints u hu ≫ pullback.fst _ _ = _)).trans
            ((Category.assoc _ _ _).symm.trans
              (congrArg (· ≫ nerveMap D.AvoidsInsertion.ι) (pullback.lift_fst _ _ _ :
                I.dropInclusion ≫ pullback.fst _ _ = _))))) d) y
      exact congrArg (fun c : ComposableArrows (Operation D.positions) _ =>
        c.obj (ε.toOrderHom 0)) h
  let g := Subcomplex.lift (I.dropInclusion : I.dropFibre ω ⟶ _)
    (B := sievePart (stagePointsBase ω β) (I.region B) (forgetStagePoints u hu)) (by
      rintro d _ ⟨y, rfl⟩
      exact hg d y)
  have hgι : g ≫ I.forgetPart β u hu = ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, SSet.ι₀_fst, forgetPart, lift_fst]
      refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      exact (Category.assoc _ _ _).trans ((congrArg (g ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans
          ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))))
    · rw [Category.assoc, SSet.ι₀_snd, forgetPart, lift_snd, SSet.comp_const]
  have hk' : I.fibreFromForget hW u hu hub I.longAvoiding ≫ k =
      I.dropInclusion ≫ I.fromForget hW u hu hub := pullback.lift_snd _ _ _
  have hι : ι₀ ≫ I.regionMap hW u hu hub = I.dropInclusion ≫ forgetStagePoints u hu := by
    rw [← hgι, Category.assoc, I.forgetPart_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Subcomplex.lift_ι _ _))
  have hmem : ∀ d y, y ∈ (sievePart (stagePointsBase ω β) (I.region B) ((I.dropInclusion ≫
      I.fromForget hW u hu hub) ≫ sieveExtension.toBase _ _ _)).obj d := fun d y => by
    have h := (Category.assoc I.dropInclusion (I.fromForget hW u hu hub) _).trans
      (congrArg (I.dropInclusion ≫ ·) (sieveExtension.lift_toBase _ _ _))
    rw [h]
    exact hg d y
  have hfrom : ∀ d (y : (I.dropFibre ω).obj d),
      (sieveExtension.part (I.dropInclusion ≫ I.fromForget hW u hu hub)).app d ⟨y, hmem d y⟩ =
        (g ≫ I.forgetPart β u hu).app d y := fun d y => by
    refine Eq.trans ?_ (sieveExtension.part_lift _ _ (I.forgetPart_comp hW u hu hub) _ ?_ (hg d y))
    · exact (sieveExtension.part_app_comp rfl y _ _).symm
    · rw [sieveExtension.lift_toBase]
      exact hg d y
  refine ⟨r ≫ fst _ _, ?_, ?_⟩
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun y => ?_
    change ((sieveExtension.part k).app d ⟨_, hk d _⟩).1 = y
    exact (congrArg Prod.fst ((sieveExtension.part_app_comp hk' y (hk d _) (hmem d y)).trans
      ((hfrom d y).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hgι d) y)))).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.ι₀_fst (I.dropFibre ω)) d) y)
  · refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hk').trans ?_)
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine sieveExtension.hom_ext ?_ fun e t ht ht' => ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (sieveExtension.lift_toBase _ _ _)).trans hι.symm))).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hr₂.symm).trans hr)
    · refine ((sieveExtension.part_app_comp rfl t (hmem e _) ht).symm.trans
        ((hfrom e _).trans ?_))
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app hgι e) _).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hr₂ e) t).symm

end InsertionData.SingleInsertion

end LanglandsTheory

end
