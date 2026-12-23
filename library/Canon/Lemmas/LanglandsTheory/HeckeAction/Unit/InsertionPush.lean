import Canon.Lemmas.LanglandsTheory.Family.UniversalComposites
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionFibres
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionTransport

/-!
# The transport from the start to the middle of the triangle of stages

Over the stages the points of the long operation are those along the map that drops the position
and move to the points of the operation from the inserted stage by the given map, along paths
that are constant in the given spaces.

## Main definitions

* `LanglandsTheory.InsertionData.SingleInsertion.middleMap`: the map of points.

## Main results

* `LanglandsTheory.InsertionData.SingleInsertion.exists_middleTransport`: a transport whose target is
  that map of points.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsSpectral

noncomputable section

namespace LanglandsTheory.InsertionData.SingleInsertion

open InsertionStage

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {D : InsertionData π}
  (I : SingleInsertion D) {B W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  (hW : leftFibrations (lift ω β)) (u : D.forgetPoints ω ⟶ W)
  (hu : u ≫ ω = pullback.fst _ _ ≫ nerveMap (D.AvoidsInsertion.ι ⋙ D.toBaseOperation))
  (hub : u ≫ β = pullback.snd _ _ ≫ β)

/-- The start of the output in the triangle of stages. -/
abbrev trianglePart : SubOperation D.positions triangle.{w} :=
  initialPart (σ := triangle.{w}) I.output

/-- The middle of the output in the triangle of stages. -/
abbrev triangleMiddle : SubOperation D.positions triangle.{w} :=
  middlePart (σ := triangle.{w}) I.output

/-- The operation from the inserted stage to the target. -/
abbrev upperOperation : Operation D.positions :=
  (SubOperation.toOperation triangle.{w}).obj I.triangleMiddle

theorem upperOperation_ne : I.upperOperation ≠ I.longOperation ∧
    I.upperOperation ≠ I.insertOperation :=
  ⟨fun e => absurd (congrArg Operation.src e) nofun,
    fun e => absurd (congrArg Operation.src e) nofun⟩

/-- The edge of operations from the start to the middle stays in place in the given category. -/
theorem pushEdge_toBaseOperation :
    partEdge (initialPush (π := D.positions) (σ := triangle.{w}) I.output) ≫
      nerveMap (SubOperation.toOperation triangle.{w}) ≫ nerveMap D.toBaseOperation =
        SSet.const (nerveEquiv.symm (D.toBaseOperation.obj I.longOperation)) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_
  refine CategoryTheory.Functor.hext (fun i => ?_) fun i j f => ?_
  · change D.toBaseOperation.obj ((SubOperation.toOperation _).obj
      ((ComposableArrows.mk₁ (initialPush (π := D.positions) (σ := triangle.{w}) I.output)).obj
        (stdSimplex.asOrderHom t i))) = _
    generalize stdSimplex.asOrderHom t i = x
    fin_cases x <;> rfl
  · change D.toBaseOperation.map ((SubOperation.toOperation _).map
      ((ComposableArrows.mk₁ (initialPush (π := D.positions) (σ := triangle.{w}) I.output)).map
        (homOfLE ((stdSimplex.asOrderHom t).monotone f.le)))) ≍
          𝟙 (D.toBaseOperation.obj I.longOperation)
    generalize homOfLE ((stdSimplex.asOrderHom t).monotone f.le) = g
    generalize stdSimplex.asOrderHom t i = x at g
    generalize stdSimplex.asOrderHom t j = y at g
    fin_cases x <;> fin_cases y <;>
      first
        | exact (absurd g.le (by decide))
        | exact heq_of_eq (Operation.Hom.ext rfl rfl)

/-- The points over the long operation as points of the operation from the inserted stage. -/
def middleMap : I.dropFibre ω ⟶ operationPoints ω (D.toBaseOperation.obj I.upperOperation) :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (I.dropInclusion ≫ u) (by
    rw [Category.assoc, hu, ← Category.assoc, dropInclusion, pullback.lift_fst]
    exact (SSet.comp_const _ _).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (ComposableArrows.ext₀ rfl))).symm)

include hub in
/-- It keeps the base. -/
theorem middleMap_base :
    I.middleMap u hu ≫ operationPoints.base ω β _ =
      operationPoints.base ω β (D.toForgetOperation.obj I.longAvoiding) := by
  refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  exact (congrArg (I.dropInclusion ≫ ·) hub).trans (pullback.lift_snd_assoc _ _ _ _)

/-- The constant paths in the given spaces over the edge of stages. -/
def middlePath : I.dropFibre ω ⊗ Δ[1] ⟶ stagePoints (D := D) ω :=
  pullback.lift (snd _ _ ≫ partEdge (initialPush (π := D.positions) (σ := triangle.{w}) I.output) ≫
      nerveMap (SubOperation.toOperation triangle.{w}))
    (fst _ _ ≫ I.dropInclusion ≫ u) (by
      rw [Category.assoc, Category.assoc, I.pushEdge_toBaseOperation, Category.assoc,
        Category.assoc, hu, ← Category.assoc I.dropInclusion, dropInclusion, pullback.lift_fst]
      exact (SSet.comp_const _ _).trans (((congrArg (_ ≫ ·) (SSet.const_comp _ _)).trans
        (SSet.comp_const _ _)).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))).symm)

/-- They start over the long operation. -/
theorem ι₀_middlePath : ι₀ ≫ I.middlePath u hu = I.dropInclusion ≫ forgetStagePoints u hu := by
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine Eq.trans ?_ ((congrArg (I.dropInclusion ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
      (Category.assoc _ _ _).symm)
    refine (((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) (Category.assoc _ _ _))).symm.trans
      (congrArg (· ≫ nerveMap (SubOperation.toOperation triangle.{w}))
        (ι₀_snd_partEdge _ _))).trans ?_
    refine (const_nerveMap _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
    exact ((congrArg (· ≫ nerveMap D.AvoidsInsertion.ι) (pullback.lift_fst _ _ _ :
      I.dropInclusion ≫ pullback.fst (nerveMap D.toForgetOperation) ω = _)).trans
      (const_nerveMap D.AvoidsInsertion.ι I.longAvoiding _)).symm
  · refine (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
    refine Eq.trans (ι₀_fst_assoc _ _) ?_
    exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).symm

/-- Their points over the region are at the start. -/
theorem sievePart_middlePath_snd :
    ((sievePart (stagePointsBase ω β) (I.region B) (I.middlePath u hu)).ι ≫ snd _ _ :
      _ ⟶ (Δ[1] : SSet.{w})) = SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t =>
    SSet.stdSimplex.ext _ _ fun i => ?_
  have h := t.2 (SimplexCategory.const ⦋0⦌ d.unop i)
  replace h : ((I.middlePath u hu ≫ pullback.fst (nerveMap D.toBaseOperation) ω).app d
      t.1).obj i = I.longOperation ∨ ((I.middlePath u hu ≫
        pullback.fst (nerveMap D.toBaseOperation) ω).app d t.1).obj i = I.insertOperation := h
  rw [show I.middlePath u hu ≫ pullback.fst (nerveMap D.toBaseOperation) ω = _ from
    pullback.lift_fst _ _ _] at h
  replace h : (SubOperation.toOperation _).obj
      ((ComposableArrows.mk₁ (initialPush (π := D.positions) (σ := triangle.{w}) I.output)).obj
        (stdSimplex.asOrderHom t.1.2 i)) = I.longOperation ∨ (SubOperation.toOperation _).obj
      ((ComposableArrows.mk₁ (initialPush (π := D.positions) (σ := triangle.{w}) I.output)).obj
        (stdSimplex.asOrderHom t.1.2 i)) = I.insertOperation := h
  change stdSimplex.asOrderHom t.1.2 i = (0 : Fin 2)
  revert h
  generalize stdSimplex.asOrderHom t.1.2 i = x
  fin_cases x
  · exact fun _ => rfl
  · exact fun h => (h.elim I.upperOperation_ne.1 I.upperOperation_ne.2).elim

/-- The lift of their points over the region. -/
def middleStart : (sievePart (stagePointsBase ω β) (I.region B) (I.middlePath u hu) : SSet.{w}) ⟶
    I.dropFibre ω ⊗ Δ[1] :=
  (Subfunctor.ι _ ≫ fst _ _) ≫ ι₀

theorem middleStart_comp : I.middleStart u hu ≫ I.regionMap hW u hu hub =
    (sievePart (stagePointsBase ω β) (I.region B) (I.middlePath u hu)).ι ≫ I.middlePath u hu := by
  have e : (sievePart (stagePointsBase ω β) (I.region B) (I.middlePath u hu)).ι =
      (Subfunctor.ι _ ≫ fst _ _) ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, ι₀_fst, Category.comp_id]
    · rw [Category.assoc, ι₀_snd, SSet.comp_const, I.sievePart_middlePath_snd]
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (congrArg (· ≫ _) e).symm)
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  refine congrArg ((Subfunctor.ι _ ≫ fst _ _) ≫ ·) ?_
  rw [I.ι₀_middlePath]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, regionMap, pullback.lift_fst, Category.assoc, pullback.lift_fst,
      ι₀_snd_assoc, ← Category.assoc I.dropInclusion, dropInclusion, pullback.lift_fst]
    refine (SSet.const_comp _ _).trans (Eq.trans ?_ (const_nerveMap _ _ _).symm)
    exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
  · rw [Category.assoc, regionMap, pullback.lift_snd, Category.assoc, pullback.lift_snd,
      I.ι₀_carry]

/-- The paths over the stages. -/
def stagePath : I.dropFibre ω ⊗ Δ[1] ⟶ I.insertionSpace hW u hu hub :=
  sieveExtension.lift (I.middlePath u hu) (I.middleStart u hu) (I.middleStart_comp hW u hu hub)

theorem stagePath_toStages : I.stagePath hW u hu hub ≫ I.toStages hW u hu hub =
    snd _ _ ≫ partEdge (initialPush (π := D.positions) (σ := triangle.{w}) I.output) ≫
      nerveMap (SubOperation.toOperation triangle.{w}) :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst (nerveMap D.toBaseOperation) ω)
    (sieveExtension.lift_toBase _ _ _)).trans (pullback.lift_fst _ _ _))

theorem stagePath_toPoints : I.stagePath hW u hu hub ≫ I.toPoints hW u hu hub =
    fst _ _ ≫ I.dropInclusion ≫ u :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd (nerveMap D.toBaseOperation) ω)
    (sieveExtension.lift_toBase _ _ _)).trans (pullback.lift_snd _ _ _))

/-- They start at the points along the map that drops the position. -/
theorem ι₀_stagePath : ι₀ ≫ I.stagePath hW u hu hub = I.dropInclusion ≫ I.fromForget hW u hu hub := by
  refine (sieveExtension.comp_lift _ _ _ _).trans ((sieveExtension.lift_congr _ _
    (I.ι₀_middlePath u hu) fun d y hy hy' => ?_).trans (sieveExtension.comp_lift _ _ _ _).symm)
  refine Prod.ext (app_ext_of_isPullback (IsPullback.of_hasPullback _ _)
    (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _) ?_) rfl
  refine Eq.symm ?_
  refine Eq.trans ((ConcreteCategory.congr_hom (NatTrans.congr_app (show
    (I.forgetPart β u hu ≫ fst _ _) ≫ pullback.snd _ _ =
      Subfunctor.ι _ ≫ pullback.snd (nerveMap D.toForgetOperation) ω from
      (congrArg (· ≫ _) (lift_fst _ _)).trans (pullback.lift_snd _ _ _)) d)
      ((sievePartMap (stagePointsBase ω β) (I.region B) I.dropInclusion
        (forgetStagePoints u hu)).app d ⟨y, hy'⟩)) :) ?_
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (show
    I.dropInclusion ≫ pullback.snd (nerveMap D.toForgetOperation) ω = _ from
      pullback.lift_snd _ _ _) d) y :)

/-- Maps over an operation outside the region with the same points are equal. -/
theorem hom_ext_outside {T : SSet.{w}} {ρ : Operation D.positions}
    (hρ : ρ ≠ I.longOperation ∧ ρ ≠ I.insertOperation) {k k' : T ⟶ I.insertionSpace hW u hu hub}
    (hk : k ≫ I.toStages hW u hu hub = SSet.const (nerveEquiv.symm ρ))
    (hk' : k' ≫ I.toStages hW u hu hub = SSet.const (nerveEquiv.symm ρ))
    (h : k ≫ I.toPoints hW u hu hub = k' ≫ I.toPoints hW u hu hub) : k = k' := by
  refine sieveExtension.hom_ext (pullback.hom_ext ?_ ?_) fun e t _ ht' =>
    (I.notMem_region ((Category.assoc _ _ _).trans hk') hρ.1 hρ.2 ht').elim
  · exact (Category.assoc _ _ _).trans (hk.trans (hk'.symm.trans (Category.assoc _ _ _).symm))
  · exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)

/-- **The transport from the start to the middle.** -/
theorem exists_middleTransport :
    ∃ (T : PartTransport (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β)
      (initialPush (π := D.positions) (σ := triangle.{w}) I.output)),
      I.fibreFromForget hW u hu hub I.longAvoiding ≫ T.target ≫
        I.fibreToPoints hW u hu hub I.upperOperation = I.middleMap u hu := by
  let F := I.fibreFromForget hW u hu hub I.longAvoiding
  let G := I.fibreToPoints hW u hu hub I.upperOperation
  have : IsIso F := I.isIso_fibreFromForget_long hW u hu hub
  have : IsIso G := I.isIso_fibreToPoints hW u hu hub I.upperOperation_ne.1 I.upperOperation_ne.2
  have hFs : F ≫ pullback.snd _ _ = I.dropInclusion ≫ I.fromForget hW u hu hub :=
    pullback.lift_snd _ _ _
  have hFb : F ≫ operationPoints.base (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) _ =
      operationPoints.base ω β (D.toForgetOperation.obj I.longAvoiding) := by
    refine (pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ β) (I.fromForget_toPoints hW u hu hub)))).trans ?_
    exact (congrArg (_ ≫ ·) hub).trans (pullback.lift_snd_assoc _ _ _ _)
  have hGs : G ≫ pullback.snd _ _ = pullback.snd _ _ ≫ I.toPoints hW u hu hub :=
    pullback.lift_snd _ _ _
  have hGs' : inv G ≫ pullback.snd _ _ ≫ I.toPoints hW u hu hub = pullback.snd _ _ :=
    (congrArg (inv G ≫ ·) hGs.symm).trans (IsIso.inv_hom_id_assoc _ _)
  have hend : ι₁ ≫ I.stagePath hW u hu hub = (I.middleMap u hu ≫ inv G) ≫ pullback.snd _ _ := by
    refine I.hom_ext_outside hW u hu hub I.upperOperation_ne ?_ ?_ ?_
    · rw [Category.assoc, I.stagePath_toStages, ι₁_snd_assoc, ← Category.assoc (SSet.const _),
        SSet.const_comp, yonedaEquiv_symm_app_one, (nerve.edgeMk _).tgt_eq]
      exact const_nerveMap_toOperation _
    · rw [Category.assoc, ← pullback.condition]
      exact (congrArg (_ ≫ ·) (SSet.comp_const _ _)).trans (SSet.comp_const _ _)
    · rw [Category.assoc, I.stagePath_toPoints, ι₁_fst_assoc, Category.assoc, Category.assoc,
        hGs']
      exact (pullback.lift_snd _ _ _).symm
  let tgt := inv F ≫ I.middleMap u hu ≫ inv G
  let pth := inv F ▷ Δ[1] ≫ I.stagePath hW u hu hub
  have h₀ : pth ≫ I.toStages hW u hu hub = snd _ _ ≫
      partEdge (initialPush (π := D.positions) (σ := triangle.{w}) I.output) ≫
        nerveMap (SubOperation.toOperation triangle.{w}) := by
    simp [pth, Category.assoc, I.stagePath_toStages]
  have h₁ : pth ≫ I.toPoints hW u hu hub ≫ β = fst _ _ ≫
      operationPoints.base (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) _ := by
    rw [Category.assoc, ← Category.assoc (I.stagePath _ _ _ _), I.stagePath_toPoints,
      Category.assoc, Category.assoc, hub, whiskerRight_fst_assoc]
    refine congrArg (fst _ _ ≫ ·) ?_
    rw [IsIso.inv_comp_eq, hFb]
    exact pullback.lift_snd_assoc _ _ _ _
  have h₂ : ι₀ ≫ pth = pullback.snd _ _ := by
    rw [ι₀_comp_assoc, I.ι₀_stagePath, ← hFs, IsIso.inv_hom_id_assoc]
  have h₃ : ι₁ ≫ pth = tgt ≫ pullback.snd _ _ := by
    rw [ι₁_comp_assoc, hend, Category.assoc, Category.assoc, Category.assoc]
  exact ⟨{ target := tgt
           path := pth
           path_toOperation := h₀
           path_base := h₁
           ι₀_path := h₂
           ι₁_path := h₃ },
    (by
      change F ≫ tgt ≫ G = _
      simp [tgt])⟩

end LanglandsTheory.InsertionData.SingleInsertion

end
