import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionEdge
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.InsertionSpace

/-!
# The parts of the lower stages with the inserted output

Over the two lower stages a part with the inserted output is either the empty one, before the
insertion, or has that position alone at its level.  Its points go to those over the identity of
the source at that position, and the points of the empty part come from the points along the map
that drops the position.

## Main definitions and results

* `LanglandsTheory.InsertionData.SingleInsertion.colourPoints`: the points at the position.
* `LanglandsTheory.InsertionData.SingleInsertion.toColour`: the points over parts to those.
* `LanglandsTheory.InsertionData.SingleInsertion.unitMap`: the points of the empty part to those.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat MonoidalCategory
  CartesianMonoidalCategory LanglandsSpectral

noncomputable section

namespace LanglandsTheory.InsertionData

open InsertionStage

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {D : InsertionData π}

/-- Operations equal through identifications. -/
theorem operationHom_heq {o₁ o₂ p₁ p₂ : Operation π} (e₁ : o₁ = p₁) (e₂ : o₂ = p₂)
    (f : o₁ ⟶ o₂) (g : p₁ ⟶ p₂) (hpre : HEq f.pre g.pre) (hpost : HEq f.post g.post) :
    HEq f g := by
  subst e₁ e₂
  exact heq_of_eq (Operation.Hom.ext (eq_of_heq hpre) (eq_of_heq hpost))

namespace SingleInsertion

variable (I : SingleInsertion D) {n : ℕ} {θ : Fin (n + 1) →o Fin 2}

/-- The identity of the source at the position inserted. -/
abbrev colourOperation : Operation π :=
  ⟨D.source, D.source, 𝟙 _, I.inserted⟩

/-- The position dropped is the inserted one. -/
theorem root_eq_inserted {x : SubOperation D.positions (lowerChain θ)} (hx : ¬ D.IsKept x) :
    x.root = I.inserted := by
  refine I.eq_inserted _ ?_
  rcases h : D.drop x.root with _ | b
  · rfl
  · exact absurd (h.trans (congrArg some (D.drop_some h))) hx

/-- An operation between lower stages with the inserted output is the identity at it. -/
theorem toBaseOperation_eq_colour {x : SubOperation D.positions (lowerChain θ)}
    (hx : ¬ D.IsKept x) :
    D.toBaseOperation.obj ((SubOperation.toOperation _).obj x) = I.colourOperation :=
  congrArg (fun r => (⟨D.source, D.source, 𝟙 _, r⟩ : Operation π)) (I.root_eq_inserted hx)

/-- Maps of such operations are identities. -/
theorem toBaseOperation_map_eq_colour {x y : SubOperation D.positions (lowerChain θ)}
    (hx : ¬ D.IsKept x) (hy : ¬ D.IsKept y) (f : x ⟶ y) :
    HEq (D.toBaseOperation.map ((SubOperation.toOperation _).map f)) (𝟙 I.colourOperation) :=
  operationHom_heq (I.toBaseOperation_eq_colour hx) (I.toBaseOperation_eq_colour hy) _ _
    HEq.rfl HEq.rfl

/-- A part with the inserted output and nothing at its level: that of the insertion, before. -/
def IsEmptyPart (x : SubOperation D.positions (lowerChain (n := 1) OrderHom.id)) : Prop :=
  x.level = 0 ∧ x.last = 1

/-- Parts after the empty one are not empty, parts before one are. -/
theorem isEmptyPart_of_hom {x y : SubOperation D.positions (lowerChain (n := 1) OrderHom.id)}
    (f : x ⟶ y) (hy : IsEmptyPart y) : IsEmptyPart x :=
  ⟨le_antisymm (f.level_le.trans hy.1.le) (Fin.zero_le _),
    le_antisymm (Fin.le_last (n := 1) _) (hy.2.ge.trans f.last_le)⟩

/-- Parts after the empty one with the inserted output have it as last level. -/
theorem level_eq_last_of_not_isEmptyPart
    {x : SubOperation D.positions (lowerChain (n := 1) OrderHom.id)} (hx : ¬ IsEmptyPart x) :
    x.level = x.last := by
  obtain ⟨f, l, la, h₁, h₂, r⟩ := x
  fin_cases l <;> fin_cases la <;>
    first
      | rfl
      | (exact absurd h₂ (by decide))
      | (exact absurd ⟨rfl, rfl⟩ hx)


variable {B W : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {W' : SSet.{w}} {ω' : W' ⟶ nerve (Operation D.positions)} {κ : W' ⟶ W}
  (hκ : κ ≫ ω = ω' ≫ nerveMap D.toBaseOperation)

variable (ω) in
/-- The points at the position. -/
abbrev colourPoints : SSet.{w} :=
  pullback (SSet.const (nerveEquiv.symm I.colourOperation) : Δ[0] ⟶ nerve (Operation π)) ω

include hκ in
/-- Points over parts with the inserted output are over the identity at it. -/
theorem dropped_comp_eq_const :
    ((D.droppedPoints θ ω').ι ≫ pullback.snd _ _ ≫ κ) ≫ ω =
      SSet.const (nerveEquiv.symm I.colourOperation) := by
  rw [Category.assoc, Category.assoc, hκ, ← pullback.condition_assoc]
  ext d z
  exact CategoryTheory.Functor.hext (fun i => I.toBaseOperation_eq_colour (z.2 i))
    fun i j f => I.toBaseOperation_map_eq_colour (z.2 i) (z.2 j)
      (((pullback.fst (nerveMap (SubOperation.toOperation _)) ω').app d z.1).map f)

/-- **The points over parts with the inserted output as points at it.** -/
def toColour : (D.droppedPoints θ ω' : SSet.{w}) ⟶ I.colourPoints ω :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _)
    ((D.droppedPoints θ ω').ι ≫ pullback.snd _ _ ≫ κ)
    ((SSet.comp_const _ _).trans (I.dropped_comp_eq_const hκ).symm)

/-- The point of a point at the position. -/
theorem toColour_snd : I.toColour hκ ≫ pullback.snd _ _ =
    (D.droppedPoints θ ω').ι ≫ pullback.snd _ _ ≫ κ :=
  pullback.lift_snd _ _ _

/-- It commutes with restriction. -/
theorem toDroppedPair_toColour :
    D.toDroppedPair θ ω' ≫ I.toColour hκ = I.toColour hκ := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [Category.assoc, toColour_snd, toColour_snd]
  ext d z
  exact congrArg (κ.app d) (ConcreteCategory.congr_hom (NatTrans.congr_app (show
    partPoints.restrict ω' (lowerChain OrderHom.id) θ ≫ pullback.snd _ ω' = _ from
      pullback.lift_snd _ _ _) d) z.1)

section

variable (hW : leftFibrations (lift ω β)) (u : D.forgetPoints ω ⟶ W)
  (hu : u ≫ ω = pullback.fst _ _ ≫ nerveMap (D.AvoidsInsertion.ι ⋙ D.toBaseOperation))
  (hub : u ≫ β = pullback.snd _ _ ≫ β)

/-- The points over the long operation after the insertion are over the identity at it. -/
theorem ι₁_carry_ω :
    (ι₁ ≫ I.carry hW u hu hub) ≫ ω = SSet.const (nerveEquiv.symm I.colourOperation) := by
  rw [Category.assoc, I.carry_ω, SSet.ι₁_snd_assoc, SSet.const_comp]
  exact congrArg SSet.const (ComposableArrows.ext₀ rfl)

/-- **The map of the trivial modification**: the points of the empty part at the position. -/
def unitMap : I.dropFibre ω ⟶ I.colourPoints ω :=
  pullback.lift (SSet.stdSimplex.isTerminalObj₀.from _) (ι₁ ≫ I.carry hW u hu hub)
    ((SSet.comp_const _ _).trans (I.ι₁_carry_ω hW u hu hub).symm)

/-- The points over parts with the inserted output, all parts empty. -/
def emptyPartPoints :
    (D.droppedPoints (n := 1) OrderHom.id (I.toStages hW u hu hub) : SSet.{w}).Subcomplex where
  obj d := {z | ∀ i, IsEmptyPart (partAt _ _ z.1 i)}
  map {d d'} φ := by
    intro z hz i
    exact (congrArg IsEmptyPart (partAt_map _ _ φ z.1 i)).mpr (hz _)

/-- The points of empty parts are over the insertion. -/
theorem stages_emptyPart (d : SimplexCategoryᵒᵖ)
    (z : (I.emptyPartPoints hW u hu hub : SSet.{w}).obj d) (i : Fin (d.unop.len + 1)) :
    ((I.toStages hW u hu hub).app d ((pullback.snd _ _ : partPoints _ _ ⟶ _).app d z.1.1)).obj i =
      I.insertOperation := by
  have h := congrArg (fun c : ComposableArrows (Operation D.positions) _ => c.obj i)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation (π := D.positions)
        (lowerChain (n := 1) OrderHom.id)))
      (g := I.toStages hW u hu hub)) d) z.1.1)
  refine Eq.trans h.symm ?_
  obtain ⟨⟨f, l, la, h₁, h₂, r⟩, hp⟩ : ∃ x, partAt _ _ z.1.1 i = x := ⟨_, rfl⟩
  have he := z.2 i
  have hk : ¬ D.IsKept (partAt _ _ z.1.1 i) := z.1.2 i
  rw [hp] at he
  obtain ⟨rfl : l = 0, rfl : la = 1⟩ := he
  obtain rfl : f = 0 := le_antisymm h₁ (Fin.zero_le _)
  refine (congrArg (SubOperation.toOperation _).obj hp).trans ?_
  have hr : r = I.inserted := I.root_eq_inserted (hp ▸ hk)
  subst hr
  rfl

/-- A point all whose parts are empty is in the region. -/
theorem mem_region (d : SimplexCategoryᵒᵖ)
    (z : (I.emptyPartPoints hW u hu hub : SSet.{w}).obj d) :
    z ∈ (sievePart (stagePointsBase ω β) (I.region B)
      (((I.emptyPartPoints hW u hu hub).ι ≫ (D.droppedPoints _ _).ι ≫ pullback.snd _ _) ≫
        sieveExtension.toBase _ _ _)).obj d :=
  fun (ε : ⦋0⦌ ⟶ d.unop) => Or.inr (I.stages_emptyPart hW u hu hub d z (ε.toOrderHom 0))

/-- The points of the insertion space of points all whose parts are empty. -/
abbrev emptyPartSpace : (I.emptyPartPoints hW u hu hub : SSet.{w}) ⟶ I.insertionSpace hW u hu hub :=
  (I.emptyPartPoints hW u hu hub).ι ≫ (D.droppedPoints _ _).ι ≫ pullback.snd _ _

/-- The lift of such a point to the points over the two operations. -/
def emptyPartLift : (I.emptyPartPoints hW u hu hub : SSet.{w}) ⟶ I.dropFibre ω ⊗ Δ[1] :=
  Subcomplex.lift (𝟙 _) (fun d z _ => I.mem_region hW u hu hub d z) ≫
    sieveExtension.part (I.emptyPartSpace hW u hu hub)

/-- It lifts the point. -/
theorem emptyPartLift_regionMap : I.emptyPartLift hW u hu hub ≫ I.regionMap hW u hu hub =
    I.emptyPartSpace hW u hu hub ≫ sieveExtension.toBase _ _ _ := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sieveExtension.part_comp _)).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (Subcomplex.lift_ι _ _)).trans (Category.id_comp _))

/-- **The points along the map that drops the position of the points of empty parts.** -/
def toDropFibre : (I.emptyPartPoints hW u hu hub : SSet.{w}) ⟶ I.dropFibre ω :=
  I.emptyPartLift hW u hu hub ≫ fst _ _

/-- The lift lies after the insertion. -/
theorem emptyPartLift_eq : I.emptyPartLift hW u hu hub = I.toDropFibre hW u hu hub ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, SSet.ι₁_fst, Category.comp_id, toDropFibre]
  rw [Category.assoc, SSet.ι₁_snd, SSet.comp_const]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z =>
    SSet.stdSimplex.ext _ _ fun i => ?_
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app ((congrArg
    (· ≫ pullback.fst (nerveMap D.toBaseOperation) ω)
      (I.emptyPartLift_regionMap hW u hu hub))) d) z
  have e : (I.insertArrow.app d ((I.emptyPartLift hW u hu hub ≫ snd _ _).app d z)).obj i =
      ((I.toStages hW u hu hub).app d ((I.emptyPartSpace hW u hu hub).app d z)).obj i := by
    refine Eq.trans ?_ (congrArg (fun c : ComposableArrows (Operation D.positions) _ => c.obj i) h)
    exact congrArg (fun c : ComposableArrows (Operation D.positions) _ => c.obj i)
      (ConcreteCategory.congr_hom (NatTrans.congr_app (show
        I.regionMap hW u hu hub ≫ pullback.fst _ ω = _ from pullback.lift_fst _ _ _) d) _).symm
  replace e : (ComposableArrows.mk₁ I.longToInsert).obj
      (SSet.stdSimplex.asOrderHom ((I.emptyPartLift hW u hu hub ≫ snd _ _).app d z) i) =
        I.insertOperation := by
    exact e.trans (I.stages_emptyPart hW u hu hub d z i)
  revert e
  change (ComposableArrows.mk₁ I.longToInsert).obj _ = _ →
    SSet.stdSimplex.asOrderHom ((I.emptyPartLift hW u hu hub ≫ snd _ _).app d z) i = (1 : Fin 2)
  generalize SSet.stdSimplex.asOrderHom ((I.emptyPartLift hW u hu hub ≫ snd _ _).app d z) i = x
  fin_cases x
  · exact fun e => absurd (congrArg Operation.tgt e) nofun
  · exact fun _ => rfl

/-- **The points of empty parts at the position are those of the trivial modification.** -/
theorem toDropFibre_unitMap : I.toDropFibre hW u hu hub ≫ I.unitMap hW u hu hub =
    (I.emptyPartPoints hW u hu hub).ι ≫
      I.toColour (I.toPoints_ω hW u hu hub) := by
  refine pullback.hom_ext (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [Category.assoc, Category.assoc, toColour_snd, unitMap, pullback.lift_snd, ← Category.assoc,
    ← emptyPartLift_eq]
  have h := congrArg (· ≫ pullback.snd (nerveMap D.toBaseOperation) ω)
    (I.emptyPartLift_regionMap hW u hu hub)
  simp only [Category.assoc, regionMap, pullback.lift_snd] at h
  exact h

end

end SingleInsertion

end LanglandsTheory.InsertionData

end
