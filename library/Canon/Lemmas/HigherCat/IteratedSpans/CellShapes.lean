import Canon.HigherCat.Adjoints
import Canon.Lemmas.HigherCat.IteratedSpans.Basic

/-!
# The shapes of grids of cells

The `j`-morphisms and `(j + 1)`-morphisms of iterated spans form a bisimplicial space.  The shapes
of its grids are given by an interval in each of its two directions and by the shape of a single
object.

## Main definitions

* `HigherCat.SpanLegs.CellShape n p m ab`: the shapes of grids of cells with `ab` steps.
* `HigherCat.SpanLegs.toCellShape hp ab`: the map to them from the shapes of iterated spans.

## Main results

* `HigherCat.SpanLegs.isSpanDiagram_toCellShape`: grids of iterated spans given by diagrams on
  these shapes.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat.SpanLegs

section Index

variable {n j : ℕ} {i : Fin n}

/-- The first direction of the cells. -/
theorem cellIndexFunctor_comp_eval_first (h : (i : ℕ) + 1 = j) :
    cellIndexFunctor j n ⋙ Pi.eval (fun _ => SimplexCategory) i = CategoryTheory.Prod.fst _ _ := by
  rw [cellIndexFunctor, Functor.pi'_eval, if_neg (by omega), if_pos h]

/-- The second direction of the cells. -/
theorem cellIndexFunctor_comp_eval_second (h : (i : ℕ) = j) :
    cellIndexFunctor j n ⋙ Pi.eval (fun _ => SimplexCategory) i = CategoryTheory.Prod.snd _ _ := by
  rw [cellIndexFunctor, Functor.pi'_eval, if_neg (by omega), if_neg (by omega), if_pos h]

/-- The index of a single object has no steps in the two directions of the cells and after them. -/
theorem subsingleton_cellIndexFunctor (h : j ≤ (i : ℕ) + 1) :
    Subsingleton (Fin (((cellIndexFunctor j n).obj (⦋0⦌, ⦋0⦌) i).len + 1)) := by
  have key : (cellIndexFunctor j n ⋙ Pi.eval (fun _ => SimplexCategory) i).obj (⦋0⦌, ⦋0⦌) =
      ⦋0⦌ := by
    rw [cellIndexFunctor, Functor.pi'_eval, if_neg (by omega)]
    split_ifs <;> rfl
  exact Fin.subsingleton_iff_le_one.2 (congrArg (fun a => a.len + 1) key).le

end Index

variable {n p : ℕ} (hp : p + 1 < n) {m : SegalGamma} (ab : SimplexCategory × SimplexCategory)

variable (n p m) in
/-- The shapes of single cells. -/
abbrev BaseShape : Type :=
  SpanShape m ((cellIndexFunctor (p + 1) n).obj (⦋0⦌, ⦋0⦌))

variable (n p m) in
/-- The shapes of a grid of cells: an interval in each of the two directions of the cells, and the
shape of a single cell. -/
@[ext]
structure CellShape where
  /-- The interval in the first direction. -/
  first : NonemptyInterval (Fin (ab.1.len + 1))
  /-- The interval in the second direction. -/
  second : NonemptyInterval (Fin (ab.2.len + 1))
  /-- The other directions. -/
  base : BaseShape n p m

instance : PartialOrder (CellShape n p m ab) :=
  PartialOrder.lift (fun x => (x.first, x.second, x.base)) fun _ _ h =>
    CellShape.ext (congrArg Prod.fst h) (congrArg (fun y => y.2.1) h) (congrArg (fun y => y.2.2) h)

/-- A monotone map acts on intervals. -/
def intervalMap {α β : Type} [Preorder α] [Preorder β] (f : α →o β) :
    NonemptyInterval α →o NonemptyInterval β where
  toFun := NonemptyInterval.map f
  monotone' _ _ h := ⟨f.monotone h.1, f.monotone h.2⟩

/-- The shape of a grid of cells given by the shape of its index. -/
@[simps]
def toCellShape : SpanShape m ((cellIndexFunctor (p + 1) n).obj ab) →o CellShape n p m ab where
  toFun x :=
    { first := intervalMap ((eqToHom (cellIndexFunctor_comp_eval_first
        (i := ⟨p, p.lt_succ_self.trans hp⟩) rfl)).app ab).toOrderHom (x.box ⟨p, _⟩)
      second := intervalMap ((eqToHom (cellIndexFunctor_comp_eval_second
        (i := ⟨p + 1, hp⟩) rfl)).app ab).toOrderHom (x.box ⟨p + 1, _⟩)
      base := SpanShape.map (𝟙 m) ((cellIndexFunctor (p + 1) n).map
        (Prod.mkHom default default : ab ⟶ (⦋0⦌, ⦋0⦌))) x }
  monotone' _ _ h :=
    ⟨OrderHom.monotone _ (h.1 _), OrderHom.monotone _ (h.1 _), OrderHom.monotone _ h⟩

variable {ab ab' : SimplexCategory × SimplexCategory}

/-- Reindexing the shapes of grids of cells. -/
@[simps]
def CellShape.map (θ : ab' ⟶ ab) : CellShape n p m ab' →o CellShape n p m ab where
  toFun x := ⟨intervalMap θ.1.toOrderHom x.first, intervalMap θ.2.toOrderHom x.second, x.base⟩
  monotone' _ _ h := ⟨OrderHom.monotone _ h.1, OrderHom.monotone _ h.2.1, h.2.2⟩

/-- The shapes of grids of cells are natural. -/
theorem toCellShape_map (θ : ab' ⟶ ab) (x : SpanShape m ((cellIndexFunctor (p + 1) n).obj ab')) :
    toCellShape hp ab (SpanShape.map (𝟙 m) ((cellIndexFunctor (p + 1) n).map θ) x) =
      CellShape.map θ (toCellShape hp ab' x) := by
  have h {i : Fin n} {F : SimplexCategory × SimplexCategory ⥤ SimplexCategory}
      (e : cellIndexFunctor (p + 1) n ⋙ Pi.eval (fun _ => SimplexCategory) i = F)
      (I : NonemptyInterval (Fin (((cellIndexFunctor (p + 1) n).obj ab' i).len + 1))) :
      intervalMap ((eqToHom e).app ab).toOrderHom
        (intervalMap ((cellIndexFunctor (p + 1) n).map θ i).toOrderHom I) =
      intervalMap (F.map θ).toOrderHom (intervalMap ((eqToHom e).app ab').toOrderHom I) := by
    subst e
    rfl
  refine CellShape.ext (h _ _) (h _ _) ?_
  have e : (cellIndexFunctor (p + 1) n).map θ ≫ (cellIndexFunctor (p + 1) n).map
      (Prod.mkHom default default : ab ⟶ (⦋0⦌, ⦋0⦌)) = (cellIndexFunctor (p + 1) n).map
      (Prod.mkHom default default : ab' ⟶ (⦋0⦌, ⦋0⦌)) := by
    rw [← Functor.map_comp]
    exact congrArg _ (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  exact congrArg (fun f => SpanShape.map (𝟙 m) f x) e

/-- An interval with a single place has no smaller ones. -/
theorem eq_of_le_of_fst_eq_snd {α : Type} [PartialOrder α] {I I' : NonemptyInterval α}
    (h : I' ≤ I) (hI : I.fst = I.snd) : I' = I :=
  NonemptyInterval.ext (Prod.ext (le_antisymm (I'.fst_le_snd.trans (h.2.trans hI.ge)) h.1)
    (le_antisymm h.2 (hI.ge.trans (h.1.trans I'.fst_le_snd))))

/-- The interval `I` is cut into `I₁` and `I₂`, and `I₀` is the place where they meet. -/
structure IsIntervalCut {α : Type} [Preorder α] (I I₁ I₂ I₀ : NonemptyInterval α) : Prop where
  left_fst : I₁.fst = I.fst
  left_snd : I₁.snd = I₀.fst
  right_fst : I₂.fst = I₀.snd
  right_snd : I₂.snd = I.snd
  place : I₀.fst = I₀.snd

section Cut

variable {k k' : Fin n → SimplexCategory} {i : Fin n} {x y z w : SpanShape m k}
  (h : SpanShape.IsCut i x y z w)

include h

/-- The interval in the direction of a cut. -/
theorem isIntervalCut_of_isCut {α : Type} [Preorder α] (f : Fin ((k i).len + 1) →o α) :
    IsIntervalCut (intervalMap f (x.box i)) (intervalMap f (y.box i)) (intervalMap f (z.box i))
      (intervalMap f (w.box i)) :=
  ⟨congrArg f h.left_fst, congrArg f h.left_snd, congrArg f h.right_fst, congrArg f h.right_snd,
    congrArg f h.place⟩

/-- Maps of the directions preserve cuts. -/
theorem isCut_map (g : k ⟶ k') : SpanShape.IsCut i (SpanShape.map (𝟙 m) g x)
    (SpanShape.map (𝟙 m) g y) (SpanShape.map (𝟙 m) g z) (SpanShape.map (𝟙 m) g w) where
  left_fst := congrArg (g i).toOrderHom h.left_fst
  left_snd := congrArg (g i).toOrderHom h.left_snd
  right_fst := congrArg (g i).toOrderHom h.right_fst
  right_snd := congrArg (g i).toOrderHom h.right_snd
  place := congrArg (g i).toOrderHom h.place
  others j hj := ⟨congrArg (NonemptyInterval.map _) (h.others j hj).1,
    congrArg (NonemptyInterval.map _) (h.others j hj).2.1,
    congrArg (NonemptyInterval.map _) (h.others j hj).2.2⟩
  labels := h.labels

end Cut

/-- The shape of the single cells depends only on the first directions. -/
theorem toCellShape_base_eq {x y : SpanShape m ((cellIndexFunctor (p + 1) n).obj ab)}
    (h : ∀ l : Fin n, (l : ℕ) < p → x.box l = y.box l) (hl : x.labels = y.labels) :
    (toCellShape hp ab x).base = (toCellShape hp ab y).base := by
  refine SpanShape.ext (funext fun l => ?_) hl
  by_cases hlp : (l : ℕ) < p
  · exact congrArg (NonemptyInterval.map _) (h l hlp)
  · have := subsingleton_cellIndexFunctor (n := n) (j := p + 1) (i := l) (by omega)
    exact NonemptyInterval.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))

variable {R : Type} [SmallCategory R] {S : Set R}

/-- The grids of single cells in a diagram on the shapes of grids of cells. -/
def CellShape.incl (I : NonemptyInterval (Fin (ab.1.len + 1)))
    (J : NonemptyInterval (Fin (ab.2.len + 1))) : BaseShape n p m →o CellShape n p m ab where
  toFun d := ⟨I, J, d⟩
  monotone' _ _ h := ⟨le_rfl, le_rfl, h⟩

/-- The map of a diagram on the shapes of grids of cells to a smaller shape. -/
abbrev cellHom (H : (CellShape n p m ab)ᵒᵖ × R ⥤ SSet.{0}) (r : R) {X Y : CellShape n p m ab}
    (h : Y ≤ X) : H.obj (op X, r) ⟶ H.obj (op Y, r) :=
  H.map (Prod.mkHom (homOfLE h).op (𝟙 r))

theorem cellHom_comp (H : (CellShape n p m ab)ᵒᵖ × R ⥤ SSet.{0}) (r : R)
    {X Y Z : CellShape n p m ab} (h : Y ≤ X) (h' : Z ≤ Y) :
    cellHom H r h ≫ cellHom H r h' = cellHom H r (h'.trans h) :=
  (H.map_comp _ _).symm.trans (congrArg H.map (Prod.ext rfl (Category.comp_id _)))

/-- A diagram on the shapes of grids of cells that has the properties of iterated spans in each of
the two directions of the cells and in the others. -/
theorem isSpanDiagram_toCellShape (H : (CellShape n p m ab)ᵒᵖ × R ⥤ SSet.{0})
    (h₀ : ∀ I J, IsSpanDiagram S m _ ((CellShape.incl I J).monotone.functor.op.prod (𝟭 R) ⋙ H))
    (h₁ : ∀ {X Y Z W : CellShape n p m ab} (hY : Y ≤ X) (hZ : Z ≤ X) (hWY : W ≤ Y) (hWZ : W ≤ Z)
      (r : R), IsIntervalCut X.first Y.first Z.first W.first →
      (∀ T ∈ [Y, Z, W], T.second = X.second ∧ T.base = X.base) →
      IsHomotopyPullback (cellHom H r hY) (cellHom H r hZ) (cellHom H r hWY) (cellHom H r hWZ))
    (h₂ : ∀ {X Y Z W : CellShape n p m ab} (hY : Y ≤ X) (hZ : Z ≤ X) (hWY : W ≤ Y) (hWZ : W ≤ Z)
      (r : R), IsIntervalCut X.second Y.second Z.second W.second →
      (∀ T ∈ [Y, Z, W], T.first = X.first ∧ T.base = X.base) →
      IsHomotopyPullback (cellHom H r hY) (cellHom H r hZ) (cellHom H r hWY) (cellHom H r hWZ))
    (h₃ : ∀ {X Y : CellShape n p m ab} (h : Y ≤ X) (r : R) (i : Fin n), (i : ℕ) < p →
      (X.base.box i).fst = (X.base.box i).snd → (∀ l < i, Y.base.box l = X.base.box l) →
      Y.base.labels = X.base.labels → IsWeakEquivalence (cellHom H r h))
    (h₄ : ∀ {X Y : CellShape n p m ab} (h : Y ≤ X) (r : R), X.first.fst = X.first.snd →
      Y.base = X.base → IsWeakEquivalence (cellHom H r h)) :
    IsSpanDiagram S m _ ((toCellShape hp ab).monotone.functor.op.prod (𝟭 R) ⋙ H) := by
  refine ⟨fun r => ⟨fun x => ((h₀ _ _).1 r).kanComplex (op (toCellShape hp ab x.unop).base),
    fun {i x y z w} c hy hz hwy hwz => ?_, fun {i x y} h hi hj hl => ?_, fun {ι _} x U hU =>
      ((h₀ _ _).1 r).isWeakEquivalence_lift (toCellShape hp ab x).base U hU⟩,
    fun r hr x => (h₀ _ _).2 r hr (op (toCellShape hp ab x.unop).base)⟩
  · by_cases hi : (i : ℕ) = p
    · obtain rfl : i = ⟨p, p.lt_succ_self.trans hp⟩ := Fin.ext hi
      have hs := c.others ⟨p + 1, hp⟩ (by simp)
      have hb (l : Fin n) (hl : (l : ℕ) < p) := c.others l (by rintro rfl; simp at hl)
      refine h₁ _ _ _ _ r (isIntervalCut_of_isCut c _) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨congrArg (intervalMap _) hs.1,
          toCellShape_base_eq hp (fun l hl => (hb l hl).1) c.labels.1⟩,
        ⟨congrArg (intervalMap _) hs.2.1,
          toCellShape_base_eq hp (fun l hl => (hb l hl).2.1) c.labels.2.1⟩,
        ⟨congrArg (intervalMap _) hs.2.2,
          toCellShape_base_eq hp (fun l hl => (hb l hl).2.2) c.labels.2.2⟩⟩
    have hf := c.others ⟨p, p.lt_succ_self.trans hp⟩ (by rintro rfl; simp at hi)
    by_cases hi' : (i : ℕ) = p + 1
    · obtain rfl : i = ⟨p + 1, hp⟩ := Fin.ext hi'
      have hb (l : Fin n) (hl : (l : ℕ) < p) := c.others l (by rintro rfl; simp at hl)
      refine h₂ _ _ _ _ r (isIntervalCut_of_isCut c _) ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨⟨congrArg (intervalMap _) hf.1,
          toCellShape_base_eq hp (fun l hl => (hb l hl).1) c.labels.1⟩,
        ⟨congrArg (intervalMap _) hf.2.1,
          toCellShape_base_eq hp (fun l hl => (hb l hl).2.1) c.labels.2.1⟩,
        ⟨congrArg (intervalMap _) hf.2.2,
          toCellShape_base_eq hp (fun l hl => (hb l hl).2.2) c.labels.2.2⟩⟩
    · have hs := c.others ⟨p + 1, hp⟩ (by rintro rfl; simp at hi')
      have key : ∀ {X Y Z W : CellShape n p m ab} (hY : Y ≤ X) (hZ : Z ≤ X) (hWY : W ≤ Y)
          (hWZ : W ≤ Z), Y.first = X.first → Z.first = X.first → W.first = X.first →
          Y.second = X.second → Z.second = X.second → W.second = X.second →
          SpanShape.IsCut i X.base Y.base Z.base W.base → IsHomotopyPullback (cellHom H r hY)
            (cellHom H r hZ) (cellHom H r hWY) (cellHom H r hWZ) := by
        rintro ⟨I, J, dX⟩ ⟨_, _, dY⟩ ⟨_, _, dZ⟩ ⟨_, _, dW⟩ hY hZ hWY hWZ rfl rfl rfl rfl rfl rfl h
        exact ((h₀ _ _).1 r).isHomotopyPullback h hY.2.2 hZ.2.2 hWY.2.2 hWZ.2.2
      exact key _ _ _ _ (congrArg (intervalMap _) hf.1) (congrArg (intervalMap _) hf.2.1)
        (congrArg (intervalMap _) hf.2.2) (congrArg (intervalMap _) hs.1)
        (congrArg (intervalMap _) hs.2.1) (congrArg (intervalMap _) hs.2.2) (isCut_map c _)
  · obtain hi' | hi' | hi' := lt_trichotomy (i : ℕ) p
    · exact h₃ _ r i hi' (congrArg (OrderHom.toFun _) hi)
        (fun l hl => congrArg (NonemptyInterval.map _) (hj l hl)) hl
    · obtain rfl : i = ⟨p, p.lt_succ_self.trans hp⟩ := Fin.ext hi'
      exact h₄ _ r (congrArg (OrderHom.toFun _) hi)
        (toCellShape_base_eq hp (fun l hl => hj l hl) hl)
    · have e : toCellShape hp ab y = toCellShape hp ab x := by
        refine CellShape.ext (congrArg (intervalMap _) (hj _ hi')) (congrArg (intervalMap _) ?_)
          (toCellShape_base_eq hp (fun l hl => hj l (hl.trans hi')) hl)
        obtain hq | hq := (Nat.succ_le_of_lt hi').lt_or_eq
        · exact hj _ hq
        · obtain rfl : i = ⟨p + 1, hp⟩ := Fin.ext hq.symm
          exact eq_of_le_of_fst_eq_snd (h.1 _) hi
      have key : ∀ {X Y : CellShape n p m ab} (h : Y ≤ X), Y = X →
          IsWeakEquivalence (cellHom H r h) := by
        rintro _ Y h rfl
        have e : cellHom H r h = 𝟙 _ := H.map_id (op Y, r)
        exact e ▸ isWeakEquivalence_id _
      exact key _ e

end HigherCat.SpanLegs
