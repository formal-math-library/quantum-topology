import Canon.InfinityCat.CorrespondenceFamily

/-!
# An operad with a stage at which a position is inserted

Let two maps `action, forget : source ⟶ target` of a category of operators differ in that the
second first drops some positions of the source.  The stages `source ⟶ insert ⟶ target`, of
which the first two have the tuple `source`, form a category of operators in which the first map
drops these positions and the second is `action`, so that their composite acts on positions as
`forget`.  The operations and parts of chains of stages go to those of the category given; where
no position under an output is lost this keeps the base of the points over parts, so sections
pull back.

## Main definitions and results

* `LanglandsTheory.InsertionData`: two maps and the positions dropped.
* `LanglandsTheory.InsertionData.positions`: the category of operators of stages.
* `LanglandsTheory.InsertionData.toBasePoints`: the points over parts to those of the given category.
* `LanglandsTheory.InsertionData.isCorrespondenceSection_toBasePoints`: sections pull back where no
  position under an output is lost.
-/

universe w

open CategoryTheory Limits Simplicial Opposite InfinityCat MonoidalCategory
  CartesianMonoidalCategory

noncomputable section

namespace LanglandsTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}

/-- Two maps with one source and target, the second dropping some positions and then being the
first on positions. -/
structure InsertionData (π : O ⥤ FinPtd.{w}) where
  /-- The source. -/
  source : O
  /-- The target. -/
  target : O
  /-- The map that keeps all positions. -/
  action : source ⟶ target
  /-- The map that drops positions. -/
  forget : source ⟶ target
  /-- The positions kept. -/
  drop : Fin (π.obj source).card → Option (Fin (π.obj source).card)
  /-- A position that is kept stays. -/
  drop_some : ∀ {a b}, drop a = some b → b = a
  /-- The second map on positions. -/
  map_forget : ∀ a, positionMap π forget a = (drop a).bind (positionMap π action)

/-- The stages: the source before and after the insertion, and the target. -/
inductive InsertionStage : Type w
  /-- The source, before or after the insertion. -/
  | lower (inserted : Bool)
  /-- The target. -/
  | target

namespace InsertionStage

/-- The order of the stages. -/
def rank : InsertionStage.{w} → ℕ
  | lower false => 0
  | lower true => 1
  | target => 2

instance category : Category.{0} InsertionStage.{w} where
  Hom x y := PLift (x.rank ≤ y.rank)
  id _ := ⟨le_rfl⟩
  comp f g := ⟨f.down.trans g.down⟩

/-- The two lower stages as a chain. -/
def lowerPair : Fin 2 ⥤ InsertionStage.{w} where
  obj i := lower (decide (i = 1))
  map {i j} f := ⟨by
    have := f.le
    fin_cases i <;> fin_cases j <;> simp_all [rank]⟩

end InsertionStage

namespace InsertionData

open InsertionStage

variable (D : InsertionData π)

/-- The tuple of a stage. -/
def baseObj : InsertionStage.{w} → O
  | .lower _ => D.source
  | .target => D.target

/-- The map of a pair of stages. -/
def baseMap : ∀ {x y : InsertionStage.{w}}, (x ⟶ y) → (D.baseObj x ⟶ D.baseObj y)
  | .lower _, .lower _, _ => 𝟙 D.source
  | .lower _, .target, _ => D.action
  | .target, .target, _ => 𝟙 D.target
  | .target, .lower a, f => absurd f.down (by cases a <;> simp [rank])

/-- The stages in the given category. -/
def toBase : InsertionStage.{w} ⥤ O where
  obj := D.baseObj
  map := D.baseMap
  map_id x := by cases x <;> rfl
  map_comp {x y z} f g := by
    rcases x with ⟨_ | _⟩ | _ <;> rcases y with ⟨_ | _⟩ | _ <;> rcases z with ⟨_ | _⟩ | _ <;>
      first
        | exact (Category.id_comp _).symm
        | exact (Category.comp_id _).symm
        | (obtain ⟨h⟩ := f; simp [rank] at h; done)
        | (obtain ⟨h⟩ := g; simp [rank] at h)

/-- The map of positions of a pair of stages. -/
def stageMap : ∀ {x y : InsertionStage.{w}}, (x ⟶ y) →
    (π.obj (D.baseObj x) ⟶ π.obj (D.baseObj y))
  | .lower false, .lower true, _ => D.drop
  | .lower false, .lower false, _ => 𝟙 _
  | .lower true, .lower true, _ => 𝟙 _
  | .lower true, .lower false, f => absurd f.down (by simp [rank])
  | .lower false, .target, _ => π.map D.forget
  | .lower true, .target, _ => π.map D.action
  | .target, .target, _ => 𝟙 _
  | .target, .lower a, f => absurd f.down (by cases a <;> simp [rank])

/-- **The category of operators of stages.** -/
def positions : InsertionStage.{w} ⥤ FinPtd.{w} where
  obj x := π.obj (D.baseObj x)
  map := D.stageMap
  map_id x := by rcases x with ⟨_ | _⟩ | _ <;> rfl
  map_comp {x y z} f g := by
    rcases x with ⟨_ | _⟩ | _ <;> rcases y with ⟨_ | _⟩ | _ <;> rcases z with ⟨_ | _⟩ | _ <;>
      first
        | (obtain ⟨h⟩ := f; simp [rank] at h; done)
        | (obtain ⟨h⟩ := g; simp [rank] at h; done)
        | exact (Category.id_comp _).symm
        | exact (Category.comp_id _).symm
        | exact funext D.map_forget

/-- What the stages keep goes to the same position in the given category. -/
theorem positionMap_of_positions : ∀ {x y : InsertionStage.{w}} (f : x ⟶ y) {a b},
    positionMap D.positions f a = some b → positionMap π (D.toBase.map f) a = some b
  | .lower false, .lower false, _, a, _, h => (congrFun (π.map_id _) a).trans h
  | .lower false, .lower true, _, a, _, h =>
    (congrFun (π.map_id _) a).trans (congrArg some (D.drop_some h).symm)
  | .lower false, .target, _, a, _, h => by
    obtain ⟨c, hc, hb⟩ := Option.bind_eq_some_iff.1 ((D.map_forget a).symm.trans h)
    obtain rfl := D.drop_some hc
    exact hb
  | .lower true, .lower false, f, _, _, _ => absurd f.down (by simp [rank])
  | .lower true, .lower true, _, a, _, h => (congrFun (π.map_id _) a).trans h
  | .lower true, .target, _, _, _, h => h
  | .target, .lower b, f, _, _, _ => absurd f.down (by cases b <;> simp [rank])
  | .target, .target, _, a, _, h => (congrFun (π.map_id _) a).trans h

/-- Away from the source nothing is lost. -/
theorem positions_map_of_ne {x y : InsertionStage.{w}} (hx : x ≠ .lower false) (f : x ⟶ y) :
    D.positions.map f = π.map (D.toBase.map f) := by
  rcases x with ⟨_ | _⟩ | _ <;> rcases y with ⟨_ | _⟩ | _ <;>
    first
      | exact absurd rfl hx
      | (obtain ⟨h⟩ := f; simp [rank] at h; done)
      | exact (π.map_id _).symm
      | rfl

/-- The operations of stages as operations of the given category. -/
def toBaseOperation : Operation D.positions ⥤ Operation π where
  obj ρ := ⟨D.toBase.obj ρ.src, D.toBase.obj ρ.tgt, D.toBase.map ρ.hom, ρ.root⟩
  map f := ⟨D.toBase.map f.pre, D.toBase.map f.post,
    by rw [← D.toBase.map_comp, ← D.toBase.map_comp, f.fac],
    D.positionMap_of_positions f.post f.map_root⟩
  map_id _ := Operation.Hom.ext (D.toBase.map_id _) (D.toBase.map_id _)
  map_comp _ _ := Operation.Hom.ext (D.toBase.map_comp _ _) (D.toBase.map_comp _ _)

variable {n m : ℕ}

/-- The parts of a chain of stages as parts of the chain in the given category. -/
def toBaseParts (τ : ComposableArrows InsertionStage.{w} n) :
    SubOperation D.positions τ ⥤ SubOperation π (τ ⋙ D.toBase) where
  obj x := ⟨x.first, x.level, x.last, x.first_le, x.le_last, x.root⟩
  map f := ⟨f.first_le, f.level_le, f.last_le, D.positionMap_of_positions _ f.map_root⟩

/-- The parts keep their operations. -/
theorem toBaseParts_toOperation (τ : ComposableArrows InsertionStage.{w} n) :
    D.toBaseParts τ ⋙ SubOperation.toOperation _ =
      SubOperation.toOperation τ ⋙ D.toBaseOperation :=
  rfl

variable {B E W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} {ω' : W' ⟶ nerve (Operation D.positions)} {κ : W' ⟶ W}
  (hκ : κ ≫ ω = ω' ≫ nerveMap D.toBaseOperation)

/-- **The points over the parts of a chain of stages to those of the chain of tuples.** -/
def toBasePoints (τ : ComposableArrows InsertionStage.{w} n) :
    partPoints ω' τ ⟶ partPoints ω (τ ⋙ D.toBase) :=
  pullback.lift (pullback.fst _ _ ≫ nerveMap (D.toBaseParts τ)) (pullback.snd _ _ ≫ κ) (by
    rw [Category.assoc, Category.assoc, hκ, ← pullback.condition_assoc]
    exact congrArg (pullback.fst _ _ ≫ ·)
      (congrArg nerveMap (D.toBaseParts_toOperation τ)))

/-- The part of a point. -/
theorem toBasePoints_fst (τ : ComposableArrows InsertionStage.{w} n) :
    D.toBasePoints hκ τ ≫ pullback.fst (nerveMap (SubOperation.toOperation _)) ω =
      pullback.fst _ _ ≫ nerveMap (D.toBaseParts τ) :=
  pullback.lift_fst _ _ _

/-- It commutes with restriction. -/
theorem restrict_toBasePoints (τ : ComposableArrows InsertionStage.{w} n)
    (θ : Fin (m + 1) →o Fin (n + 1)) :
    partPoints.restrict ω' τ θ ≫ D.toBasePoints hκ τ =
      D.toBasePoints hκ (τ.whiskerLeft θ.monotone.functor) ≫
        partPoints.restrict ω (τ ⋙ D.toBase) θ := by
  refine pullback.hom_ext (f := nerveMap (SubOperation.toOperation (τ ⋙ D.toBase))) (g := ω) ?_ ?_
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (partPoints.restrict ω' τ θ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (D.toBasePoints hκ (τ.whiskerLeft θ.monotone.functor) ≫ ·) (pullback.lift_fst _ _ _)).symm
    refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
    refine (congrArg (· ≫ nerveMap (D.toBaseParts τ)) (pullback.lift_fst _ _ _)).trans ?_
    exact (congrArg (· ≫ nerveMap (SubOperation.restrict (τ ⋙ D.toBase) θ))
      (D.toBasePoints_fst hκ (τ.whiskerLeft θ.monotone.functor))).symm
  · refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine (congrArg (partPoints.restrict ω' τ θ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_
    refine Eq.trans ?_ (congrArg (D.toBasePoints hκ (τ.whiskerLeft θ.monotone.functor) ≫ ·) (pullback.lift_snd _ _ _)).symm
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ κ) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _).symm

/-- A part at whose level no position under its output is lost. -/
def IsLossless {τ : ComposableArrows InsertionStage.{w} n}
    (x : SubOperation D.positions τ) : Prop :=
  ((D.toBaseParts τ).obj x).leaves = x.leaves

/-- Parts at the inserted stage or later lose nothing. -/
theorem isLossless_of_ne {τ : ComposableArrows InsertionStage.{w} n}
    {x : SubOperation D.positions τ} (hx : τ.obj x.level ≠ .lower false) : D.IsLossless x := by
  refine Finset.ext fun a => SubOperation.mem_leaves.trans
    (Iff.trans ?_ (SubOperation.mem_leaves (x := x)).symm)
  exact iff_of_eq (congrArg (fun u : Fin _ → Option _ => u a = some x.root)
    (D.positions_map_of_ne hx (τ.map (homOfLE x.le_last))).symm)

omit D in
/-- The maps induced on equal sets of positions by maps that agree there are equal. -/
theorem _root_.LanglandsTheory.heq_leavesMap {a b : ℕ} {Sx Tx : Finset (Fin a)}
    {Sy Ty : Finset (Fin b)} (hx : Sx = Tx) (hy : Sy = Ty) (u v : Fin a → Option (Fin b))
    (huv : ∀ c ∈ Tx, u c = v c) :
    HEq (fun i : Fin Sx.card => (u (Sx.orderEmbOfFin rfl i)).bind fun c =>
        if h : c ∈ Sy then some ((Sy.orderIsoOfFin rfl).symm ⟨c, h⟩) else none)
      (fun i : Fin Tx.card => (v (Tx.orderEmbOfFin rfl i)).bind fun c =>
        if h : c ∈ Ty then some ((Ty.orderIsoOfFin rfl).symm ⟨c, h⟩) else none) := by
  subst hx hy
  refine heq_of_eq (funext fun i => ?_)
  rw [huv _ (Sx.orderEmbOfFin_mem rfl i)]

/-- Over parts that lose nothing the positions agree. -/
theorem comp_toFinPtd {τ : ComposableArrows InsertionStage.{w} n}
    (G : ComposableArrows (SubOperation D.positions τ) m) (hG : ∀ i, D.IsLossless (G.obj i)) :
    G ⋙ D.toBaseParts τ ⋙ SubOperation.toFinPtd _ = G ⋙ SubOperation.toFinPtd τ := by
  refine CategoryTheory.Functor.hext (fun i => congrArg (fun s => FinPtd.of (Finset.card s)) (hG i))
    fun i j f => ?_
  let g : G.obj i ⟶ G.obj j := G.map f
  refine heq_leavesMap (hG i) (hG j) _ _ fun c hc => ?_
  have e : τ.map (homOfLE (G.obj i).le_last) = τ.map (homOfLE g.level_le) ≫
      τ.map (homOfLE (G.obj j).le_last) ≫ τ.map (homOfLE g.last_le) := by
    rw [SubOperation.map_map, SubOperation.map_map]
  have h : positionMap D.positions (τ.map (homOfLE g.level_le) ≫
      τ.map (homOfLE (G.obj j).le_last) ≫ τ.map (homOfLE g.last_le)) c =
      some (G.obj i).root := by
    rw [← e]
    exact SubOperation.mem_leaves.1 hc
  replace h := (positionMap_comp D.positions _ _ c).symm.trans h
  obtain ⟨b, hb, -⟩ := Option.bind_eq_some_iff.1 h
  exact (D.positionMap_of_positions _ hb).trans hb.symm

/-- Points over parts that lose nothing keep their base. -/
theorem comp_toBasePoints_base {τ : ComposableArrows InsertionStage.{w} n} {T : SSet.{w}}
    (g : T ⟶ partPoints ω' τ)
    (hg : ∀ (d : SimplexCategoryᵒᵖ) (t : T.obj d) k,
      D.IsLossless (((g ≫ pullback.fst (nerveMap (SubOperation.toOperation τ)) ω').app d t).obj k)) :
    g ≫ D.toBasePoints hκ τ ≫ partPoints.base ω β (τ ⋙ D.toBase) =
      g ≫ partPoints.base ω' (κ ≫ β) τ := by
  refine congrArg (g ≫ ·) (comp_lift _ _ _) |>.trans ?_
  rw [partPoints.base, comp_lift, comp_lift]
  refine congrArg₂ lift ?_ ?_
  · exact congrArg (g ≫ ·) ((pullback.lift_snd_assoc _ _ _ _).trans (Category.assoc _ _ _))
  · refine (congrArg (g ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ nerveMap (SubOperation.toFinPtd _)) (D.toBasePoints_fst hκ τ)).trans
        (Category.assoc _ _ _)))).trans ?_
    ext d t
    exact D.comp_toFinPtd _ (hg d t)

/-- **Sections pull back to chains of stages where nothing is lost.** -/
theorem isCorrespondenceSection_toBasePoints {τ : ComposableArrows InsertionStage.{w} n}
    {s : partPoints ω (τ ⋙ D.toBase) ⟶ E}
    (hs : IsCorrespondenceSection ω β p (τ ⋙ D.toBase) s)
    (hτ : ∀ x : SubOperation D.positions τ, D.IsLossless x) :
    IsCorrespondenceSection ω' (κ ≫ β) p τ (D.toBasePoints hκ τ ≫ s) := by
  refine ⟨?_, fun e he => hs.2 _ ?_⟩
  · rw [Category.assoc, hs.1]
    exact (Category.id_comp _).symm.trans ((D.comp_toBasePoints_base hκ (𝟙 _)
      fun _ _ _ => hτ _).trans (Category.id_comp _))
  · have h := ConcreteCategory.congr_hom (NatTrans.congr_app (D.toBasePoints_fst hκ τ) (op ⦋1⦌)) e
    rw [NatTrans.comp_app_apply] at h
    exact (congrArg SubOperation.IsLevelEdge h).mpr he

end InsertionData

end LanglandsTheory
