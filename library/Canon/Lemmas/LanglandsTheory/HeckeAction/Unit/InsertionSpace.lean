import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionForget
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.SieveExtension
import Canon.Lemmas.LanglandsSpectral.HK.Family.SplitExtends

/-!
# The space over the operations of stages

Let one position be inserted before a target with one position, let the spaces `W` form a left
fibration over operations and base, and let `u` map the points along the map that drops the
position to those along the map that keeps all.  The spaces over the operations of stages are
those of `W`, except over the long operation and the insertion of the position, where they are
the points along the map that drops it, carried by `u` and onward by transport.  They form a left
fibration, and the points along the map that drops the position map to them.

## Main definitions and results

* `LanglandsTheory.InsertionData.SingleInsertion`: one position inserted before one position.
* `LanglandsTheory.InsertionData.SingleInsertion.insertionSpace`, with `toStages`, `toPoints` and
  `fromForget`.
* `LanglandsTheory.InsertionData.SingleInsertion.leftFibrations_insertionSpace`.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace LanglandsTheory.InsertionData

open InsertionStage

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} (D : InsertionData π)

/-- One position is inserted before a target with one position. -/
structure SingleInsertion where
  /-- The position inserted. -/
  inserted : Fin (π.obj D.source).card
  drop_inserted : D.drop inserted = none
  eq_inserted : ∀ c, D.drop c = none → c = inserted
  /-- The position of the target. -/
  output : Fin (π.obj D.target).card
  eq_output : ∀ r, r = output
  map_inserted : positionMap π D.action inserted = some output

variable {D}

/-- The operations of stages have at most one map between two. -/
theorem subsingleton_hom (ρ ρ' : Operation D.positions) : Subsingleton (ρ ⟶ ρ') :=
  have (x y : InsertionStage.{w}) : Subsingleton (x ⟶ y) := ⟨fun ⟨_⟩ ⟨_⟩ => rfl⟩
  ⟨fun _ _ => Operation.Hom.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩

/-- Maps to the nerve of operations of stages with the same operations are equal. -/
theorem hom_ext_stages {T : SSet.{w}} {a b : T ⟶ nerve (Operation D.positions)}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d) i, (a.app d t).obj i = (b.app d t).obj i) :
    a = b :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t =>
    CategoryTheory.Functor.ext (h d t) fun _ _ _ => (subsingleton_hom _ _).elim _ _

namespace SingleInsertion

variable (I : SingleInsertion D)

/-- The long operation. -/
abbrev longOperation : Operation D.positions :=
  ⟨lower false, InsertionStage.target, ⟨Nat.zero_le _⟩, I.output⟩

/-- The insertion of the position. -/
abbrev insertOperation : Operation D.positions :=
  ⟨lower false, lower true, ⟨Nat.zero_le _⟩, I.inserted⟩

/-- The long operation, as one avoiding the insertion. -/
abbrev longAvoiding : D.AvoidsInsertion.FullSubcategory :=
  ⟨I.longOperation, nofun, nofun⟩

/-- The insertion is a part of the long operation. -/
def longToInsert : I.longOperation ⟶ I.insertOperation where
  pre := ⟨le_rfl⟩
  post := ⟨Nat.le_succ _⟩
  fac := rfl
  map_root := I.map_inserted

/-- The edge from the long operation to the insertion. -/
def insertArrow : (Δ[1] : SSet.{w}) ⟶ nerve (Operation D.positions) :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ I.longToInsert)

/-- The two operations and the base are a set of vertices. -/
def region (B : SSet.{w}) : Set ((nerve (Operation D.positions) ⊗ B : SSet.{w}) _⦋0⦌) :=
  {z | z.1.obj (0 : Fin 1) = I.longOperation ∨ z.1.obj (0 : Fin 1) = I.insertOperation}

variable {B : SSet.{w}}

/-- It contains the source of every edge into it. -/
theorem region_source (e : (nerve (Operation D.positions) ⊗ B : SSet.{w}) _⦋1⦌)
    (h : (nerve (Operation D.positions) ⊗ B).δ 0 e ∈ I.region B) :
    (nerve (Operation D.positions) ⊗ B).δ 1 e ∈ I.region B := by
  have g : e.1.obj (0 : Fin 2) ⟶ e.1.obj (1 : Fin 2) := e.1.map (homOfLE (Fin.zero_le _))
  change e.1.obj (1 : Fin 2) = _ ∨ e.1.obj (1 : Fin 2) = _ at h
  change e.1.obj (0 : Fin 2) = _ ∨ e.1.obj (0 : Fin 2) = _
  generalize e.1.obj (0 : Fin 2) = a at g ⊢
  generalize e.1.obj (1 : Fin 2) = b at g h
  obtain ⟨src, tgt, hom, root⟩ := a
  obtain ⟨⟨hpre⟩, ⟨hpost⟩, -, hroot⟩ := g
  rcases src with ⟨_ | _⟩ | _
  · rcases h with rfl | rfl <;> rcases tgt with ⟨_ | _⟩ | _
    all_goals try (simp [rank] at hpost; done)
    · exact Or.inl (by rw [I.eq_output root]; rfl)
    · exact Or.inr (by
        obtain rfl : I.inserted = root := Option.some_injective _ hroot
        rfl)
    · exact Or.inl (by rw [I.eq_output root]; rfl)
  all_goals (rcases h with rfl | rfl <;> simp [rank] at hpre)

variable {W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}

variable (ω) in
/-- The points over the long operation along the map that drops the position. -/
abbrev dropFibre : SSet.{w} :=
  pullback (SSet.const (nerveEquiv.symm (D.toForgetOperation.obj I.longAvoiding)) :
    Δ[0] ⟶ nerve (Operation π)) ω

variable (hW : leftFibrations (lift ω β)) (u : D.forgetPoints ω ⟶ W)
  (hu : u ≫ ω = pullback.fst _ _ ≫ nerveMap (D.AvoidsInsertion.ι ⋙ D.toBaseOperation))
  (hub : u ≫ β = pullback.snd _ _ ≫ β)

/-- A point over the long operation as a point along the map that drops the position. -/
def dropInclusion : I.dropFibre ω ⟶ D.forgetPoints ω :=
  pullback.lift (SSet.const (nerveEquiv.symm I.longAvoiding))
    (pullback.snd _ _) (by
      refine Eq.trans ?_ pullback.condition
      refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.comp_const _ _).symm)
      exact congrArg SSet.const (ComposableArrows.ext₀ rfl))

include hW hu hub in
/-- The points over the long operation carried to the insertion. -/
theorem exists_carry : ∃ ξ : I.dropFibre ω ⊗ Δ[1] ⟶ W,
    ξ ≫ ω = snd _ _ ≫ I.insertArrow ≫ nerveMap D.toBaseOperation ∧
      ξ ≫ β = fst _ _ ≫ pullback.snd _ _ ≫ β ∧ ι₀ ≫ ξ = I.dropInclusion ≫ u := by
  obtain ⟨L, hL, -, h₀⟩ := SSet.leftFibrations.exists_homotopy_lift hW
    (⊥ : (I.dropFibre ω).Subcomplex).ι
    (lift (snd _ _ ≫ I.insertArrow ≫ nerveMap D.toBaseOperation)
      (fst _ _ ≫ pullback.snd _ _ ≫ β))
    (fst _ _ ≫ Subfunctor.ι _ ≫ I.dropInclusion ≫ u) (I.dropInclusion ≫ u)
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.1.2.elim)
    (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, lift_fst, Category.assoc, lift_fst, hu,
          dropInclusion, pullback.lift_fst_assoc, ← Category.assoc ι₀, SSet.ι₀_snd]
        refine (SSet.const_comp _ _).trans (Eq.trans ?_ (SSet.const_comp _ _).symm)
        exact congrArg SSet.const (ComposableArrows.ext₀ rfl)
      · rw [Category.assoc, Category.assoc, lift_snd, Category.assoc, lift_snd, hub,
          dropInclusion, pullback.lift_snd_assoc, SSet.ι₀_fst_assoc])
    (SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun x => x.2.elim)
  have h₁ := congrArg (· ≫ fst _ _) hL
  have h₂ := congrArg (· ≫ snd _ _) hL
  simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂
  exact ⟨L, h₁, h₂, h₀⟩

/-- The carrying map. -/
def carry : I.dropFibre ω ⊗ Δ[1] ⟶ W :=
  (I.exists_carry hW u hu hub).choose

theorem carry_ω :
    I.carry hW u hu hub ≫ ω = snd _ _ ≫ I.insertArrow ≫ nerveMap D.toBaseOperation :=
  (I.exists_carry hW u hu hub).choose_spec.1

theorem carry_β : I.carry hW u hu hub ≫ β = fst _ _ ≫ pullback.snd _ _ ≫ β :=
  (I.exists_carry hW u hu hub).choose_spec.2.1

theorem ι₀_carry : ι₀ ≫ I.carry hW u hu hub = I.dropInclusion ≫ u :=
  (I.exists_carry hW u hu hub).choose_spec.2.2

variable (ω) in
/-- The points over operations of stages pulled back from `W`. -/
abbrev stagePoints : SSet.{w} := pullback (nerveMap D.toBaseOperation) ω

variable (ω β) in
/-- Their operations and base. -/
abbrev stagePointsBase : stagePoints (D := D) ω ⟶ nerve (Operation D.positions) ⊗ B :=
  lift (pullback.fst _ _) (pullback.snd _ _ ≫ β)

/-- The map from the points over the two operations. -/
def regionMap : I.dropFibre ω ⊗ Δ[1] ⟶ stagePoints (D := D) ω :=
  pullback.lift (snd _ _ ≫ I.insertArrow) (I.carry hW u hu hub)
    (by rw [Category.assoc, I.carry_ω])

/-- **The space over the operations of stages.** -/
def insertionSpace : SSet.{w} :=
  sieveExtension (stagePointsBase ω β) (I.region B) (I.regionMap hW u hu hub)

/-- The operation of stages of a point. -/
def toStages : I.insertionSpace hW u hu hub ⟶ nerve (Operation D.positions) :=
  sieveExtension.toBase _ _ _ ≫ pullback.fst _ _

/-- The point of `W` of a point. -/
def toPoints : I.insertionSpace hW u hu hub ⟶ W :=
  sieveExtension.toBase _ _ _ ≫ pullback.snd _ _

theorem toPoints_ω : I.toPoints hW u hu hub ≫ ω =
    I.toStages hW u hu hub ≫ nerveMap D.toBaseOperation :=
  (Category.assoc _ _ _).trans ((congrArg (sieveExtension.toBase _ _ _ ≫ ·)
    pullback.condition.symm).trans (Category.assoc _ _ _).symm)

include hW in
/-- **The space over the operations of stages is a left fibration** over these and the base. -/
theorem leftFibrations_insertionSpace :
    leftFibrations (lift (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β)) := by
  rw [show lift (I.toStages hW u hu hub) (I.toPoints hW u hu hub ≫ β) =
    sieveExtension.toBase _ _ _ ≫ stagePointsBase ω β from
      ((comp_lift _ _ _).trans (congrArg (lift _) (Category.assoc _ _ _).symm)).symm]
  refine leftFibrations_sieveExtension ?_ I.region_source fun {n} i hi a σ ha hσ => ?_
  · rintro _ _ _ ⟨i, hi⟩
    refine ⟨fun {a σ} sq => ?_⟩
    have := hW _ (.intro i hi)
    have ha₁ := congrArg (· ≫ fst _ _) sq.w
    have ha₂ := congrArg (· ≫ snd _ _) sq.w
    simp only [Category.assoc, lift_fst, lift_snd] at ha₁ ha₂
    have sq' : CommSq (a ≫ pullback.snd _ _) Λ[_, i].ι (lift ω β)
        (lift (σ ≫ fst _ _ ≫ nerveMap D.toBaseOperation) (σ ≫ snd _ _)) := ⟨by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst]
        rw [← pullback.condition, reassoc_of% ha₁]
      · simp only [Category.assoc, lift_snd]
        exact ha₂⟩
    have h₁ := congrArg (· ≫ fst _ _) sq'.fac_right
    have h₂ := congrArg (· ≫ snd _ _) sq'.fac_right
    simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂
    refine ⟨⟨{ l := pullback.lift (σ ≫ fst _ _) sq'.lift (by rw [Category.assoc, h₁]),
               fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ha₁]
      · rw [Category.assoc, pullback.lift_snd, sq'.fac_left]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, pullback.lift_fst]
      · rw [Category.assoc, lift_snd, pullback.lift_snd_assoc, h₂]
  · -- the stages of `σ` come from the edge
    have hreg : ∀ j : Fin (n + 2), ((SSet.yonedaEquiv (σ ≫ fst _ _)).obj j) = I.longOperation ∨
        ((SSet.yonedaEquiv (σ ≫ fst _ _)).obj j) = I.insertOperation := fun j => by
      have h := vertex_mem_fullSubcomplex_iff _ |>.1
        (hσ _ ⟨SSet.stdSimplex.obj₀Equiv.symm j, rfl⟩)
      have e : (σ ≫ fst _ _).app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm j) =
          (SSet.yonedaEquiv (σ ≫ fst _ _)).whiskerLeft
            (OrderHom.const _ j : Fin 1 →o Fin (n + 2)).monotone.functor := by
        obtain ⟨t, ht⟩ : ∃ t, SSet.yonedaEquiv.symm t = σ ≫ fst _ _ :=
          ⟨_, Equiv.symm_apply_apply _ _⟩
        rw [← ht, Equiv.apply_symm_apply]
        rfl
      exact (congrArg (fun z : ComposableArrows (Operation D.positions) 0 =>
        z.obj 0 = I.longOperation ∨ z.obj 0 = I.insertOperation) e).mp h
    classical
    let τ' : Fin (n + 2) →o Fin 2 :=
      ⟨fun j => if (SSet.yonedaEquiv (σ ≫ fst _ _)).obj j = I.longOperation then 0 else 1,
        fun j j' hjj' => by
          dsimp only
          split_ifs with h₁ h₂ h₂
          · exact le_rfl
          · exact Fin.zero_le _
          · exfalso
            have g := (SSet.yonedaEquiv (σ ≫ fst _ _)).map (homOfLE hjj')
            rw [h₂, (hreg j).resolve_left h₁] at g
            have := g.post.down
            simp [rank] at this
          · exact le_rfl⟩
    let τ : (Δ[n + 1] : SSet.{w}) ⟶ Δ[1] :=
      SSet.stdSimplex.map (SimplexCategory.Hom.mk τ')
    have hτ : τ ≫ I.insertArrow = σ ≫ fst _ _ := by
      apply SSet.yonedaEquiv.injective
      refine CategoryTheory.Functor.ext (fun j => ?_) fun _ _ _ => (subsingleton_hom _ _).elim _ _
      refine (congrArg (fun z : ComposableArrows (Operation D.positions) (n + 1) => z.obj j)
        ((congrArg SSet.yonedaEquiv
          (SSet.yonedaEquiv_symm_naturality_left (SimplexCategory.Hom.mk τ') _)).trans
            (Equiv.apply_symm_apply _ _))).trans ?_
      change (ComposableArrows.mk₁ I.longToInsert).obj (τ' j) = _
      by_cases hj : (SSet.yonedaEquiv (σ ≫ fst _ _)).obj j = I.longOperation
      · rw [show τ' j = 0 from if_pos hj, hj]
        rfl
      · rw [show τ' j = 1 from if_neg hj, (hreg j).resolve_left hj]
        rfl
    have ha₁ := congrArg (· ≫ fst _ _) ha
    have ha₂ := congrArg (· ≫ snd _ _) ha
    simp only [Category.assoc, lift_fst, lift_snd, regionMap, pullback.lift_fst,
      pullback.lift_snd_assoc, I.carry_β] at ha₁ ha₂
    have hasnd : a ≫ snd _ _ = Λ[n + 1, i].ι ≫ τ := by
      refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun t => ?_
      refine SSet.stdSimplex.ext _ _ fun j => ?_
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app
        (ha₁.trans (congrArg (Λ[n + 1, i].ι ≫ ·) hτ.symm)) d) t
      have e' : ((I.insertArrow).app d ((a ≫ snd _ _).app d t)).obj j =
          ((I.insertArrow).app d ((Λ[n + 1, i].ι ≫ τ).app d t)).obj j :=
        congrArg (fun z : ComposableArrows (Operation D.positions) _ => z.obj j) e
      replace e' : (ComposableArrows.mk₁ I.longToInsert).obj
            (SSet.stdSimplex.asOrderHom ((a ≫ snd _ _).app d t) j) =
          (ComposableArrows.mk₁ I.longToInsert).obj
            (SSet.stdSimplex.asOrderHom ((Λ[n + 1, i].ι ≫ τ).app d t) j) := e'
      change SSet.stdSimplex.asOrderHom ((a ≫ snd _ _).app d t) j =
        SSet.stdSimplex.asOrderHom ((Λ[n + 1, i].ι ≫ τ).app d t) j
      revert e'
      generalize (SSet.stdSimplex.asOrderHom ((a ≫ snd _ _).app d t)) j = x
      generalize (SSet.stdSimplex.asOrderHom ((Λ[n + 1, i].ι ≫ τ).app d t)) j = y
      fin_cases x <;> fin_cases y <;>
        first
          | exact fun _ => rfl
          | exact fun e => absurd (congrArg Operation.tgt e) nofun
    have := hW _ (.intro i hi)
    have sq : CommSq (a ≫ fst _ _ ≫ pullback.snd _ _) Λ[n + 1, i].ι (lift ω β)
        (lift (SSet.const (nerveEquiv.symm (D.toForgetOperation.obj I.longAvoiding))) (σ ≫ snd _ _)) := ⟨by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, Category.assoc, Category.assoc, lift_fst, Category.assoc, lift_fst,
          ← pullback.condition]
        exact SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ => rfl
      · simp only [Category.assoc, lift_snd]
        exact ha₂⟩
    have h₁ := congrArg (· ≫ fst _ _) sq.fac_right
    have h₂ := congrArg (· ≫ snd _ _) sq.fac_right
    simp only [Category.assoc, lift_fst, lift_snd] at h₁ h₂
    refine ⟨lift (pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) sq.lift
      ((SSet.comp_const _ _).trans h₁.symm)) τ, ?_, ?_⟩
    · rw [comp_lift]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst]
        refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
        rw [Category.assoc, pullback.lift_snd, sq.fac_left, Category.assoc]
      · rw [lift_snd, hasnd]
    · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst, regionMap, pullback.lift_fst, lift_snd_assoc, hτ]
      · simp only [Category.assoc, lift_snd, regionMap, pullback.lift_snd_assoc, I.carry_β,
          lift_fst_assoc, h₂]

/-- The points along the map that drops the position, as points over operations of stages. -/
abbrev forgetStagePoints : D.forgetPoints ω ⟶ stagePoints (D := D) ω :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap D.AvoidsInsertion.ι) u
    (by rw [Category.assoc, hu]; rfl)

omit hW in
/-- Among the operations avoiding the insertion only the long one is in the region. -/
theorem fst_eq_longAvoiding {d : SimplexCategoryᵒᵖ}
    (z : (sievePart (stagePointsBase ω β) (I.region B) (forgetStagePoints u hu) : SSet.{w}).obj d)
    (j : Fin (d.unop.len + 1)) :
    ((pullback.fst (nerveMap D.toForgetOperation) ω).app d z.1).obj j = I.longAvoiding := by
  have h := z.2 (SimplexCategory.const ⦋0⦌ d.unop j)
  replace h : ((forgetStagePoints u hu ≫ pullback.fst (nerveMap D.toBaseOperation) ω).app d
      z.1).obj j = I.longOperation ∨ ((forgetStagePoints u hu ≫
        pullback.fst (nerveMap D.toBaseOperation) ω).app d z.1).obj j = I.insertOperation := h
  rw [pullback.lift_fst] at h
  refine ObjectProperty.FullSubcategory.ext (h.resolve_right fun e => ?_)
  exact (((pullback.fst (nerveMap D.toForgetOperation) ω).app d z.1).obj j).property.2
    (congrArg Operation.tgt e)

omit hW in
/-- The operations of the part over the region are constant. -/
theorem ι_fst_eq_const :
    (Subfunctor.ι _ : (sievePart (stagePointsBase ω β) (I.region B) (forgetStagePoints u hu) :
        SSet.{w}) ⟶ D.forgetPoints ω) ≫ pullback.fst (nerveMap D.toForgetOperation) ω =
      SSet.const (nerveEquiv.symm I.longAvoiding) := by
  ext d z
  refine CategoryTheory.Functor.ext (fun j => I.fst_eq_longAvoiding u hu z j) fun _ _ _ => ?_
  exact ObjectProperty.hom_ext _ ((subsingleton_hom _ _).elim _ _)

variable (β) in
/-- The part over the region of the points along the map that drops the position. -/
def forgetPart :
    (sievePart (stagePointsBase ω β) (I.region B) (forgetStagePoints u hu) : SSet.{w}) ⟶
      I.dropFibre ω ⊗ Δ[1] :=
  lift (pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
      (Subfunctor.ι _ ≫ pullback.snd (nerveMap D.toForgetOperation) ω) (by
        refine (SSet.comp_const _ _).trans ?_
        rw [Category.assoc, ← pullback.condition, ← Category.assoc, I.ι_fst_eq_const]
        exact ((SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))).symm))
    (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2)))

theorem forgetPart_comp :
    I.forgetPart β u hu ≫ I.regionMap hW u hu hub =
      Subfunctor.ι _ ≫ forgetStagePoints u hu := by
  have hincl : (I.forgetPart β u hu ≫ fst _ _) ≫ I.dropInclusion =
      (Subfunctor.ι _ : (sievePart (stagePointsBase ω β) (I.region B) (forgetStagePoints u hu) :
        SSet.{w}) ⟶ D.forgetPoints ω) := by
    rw [forgetPart, lift_fst, dropInclusion]
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst]
      exact (SSet.comp_const _ _).trans (I.ι_fst_eq_const u hu).symm
    · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
  have hzero : I.forgetPart β u hu = (I.forgetPart β u hu ≫ fst _ _) ≫ ι₀ := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, SSet.ι₀_fst, Category.comp_id]
    · rw [Category.assoc, SSet.ι₀_snd, forgetPart, lift_snd, SSet.comp_const]
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, regionMap, pullback.lift_fst, Category.assoc, pullback.lift_fst,
      forgetPart, lift_snd_assoc, SSet.const_comp]
    ext d z
    refine CategoryTheory.Functor.ext
      (fun j => (congrArg ObjectProperty.FullSubcategory.obj
        (I.fst_eq_longAvoiding u hu z j)).symm)
      fun _ _ _ => (subsingleton_hom _ _).elim _ _
  · rw [Category.assoc, regionMap, pullback.lift_snd, Category.assoc, pullback.lift_snd, hzero,
      Category.assoc, I.ι₀_carry, ← Category.assoc, hincl]

/-- **The points along the map that drops the position map to the space over the stages.** -/
def fromForget : D.forgetPoints ω ⟶ I.insertionSpace hW u hu hub :=
  sieveExtension.lift (forgetStagePoints u hu) (I.forgetPart β u hu) (I.forgetPart_comp hW u hu hub)

theorem fromForget_toStages : I.fromForget hW u hu hub ≫ I.toStages hW u hu hub =
    pullback.fst _ _ ≫ nerveMap D.AvoidsInsertion.ι :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst (nerveMap D.toBaseOperation) ω)
    (sieveExtension.lift_toBase _ _ _)).trans (pullback.lift_fst _ _ _))

theorem fromForget_toPoints : I.fromForget hW u hu hub ≫ I.toPoints hW u hu hub = u :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd (nerveMap D.toBaseOperation) ω)
    (sieveExtension.lift_toBase _ _ _)).trans (pullback.lift_snd _ _ _))

end SingleInsertion

end LanglandsTheory.InsertionData
