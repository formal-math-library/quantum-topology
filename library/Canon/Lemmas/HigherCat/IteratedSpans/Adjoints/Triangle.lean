import Canon.HigherCat.Adjoints
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.IteratedSpans.Basic

/-!
# A span as the composite of its legs

A span `G ← M → G'` is the composite of the spans `G ← M = M` and `M = M → G'`. The three are the
sides of a triangle of spans.

## Main definitions

* `HigherCat.SpanShape.spread s t`: the map of shapes that acts by `s` on the first and by `t` on
  the last places of the intervals.

## Main results

* `HigherCat.isSpanDiagram_spread`: the triangle.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The map of shapes given by two maps of the directions: one acts on the first places of the
intervals and a greater one on the last places. -/
def SpanShape.spread {n m : ℕ} {k k' : Fin n → SimplexCategory} (s t : k' ⟶ k)
    (h : ∀ i v, (s i).toOrderHom v ≤ (t i).toOrderHom v) : SpanShape m k' →o SpanShape m k where
  toFun x := ⟨fun i => ⟨((s i).toOrderHom (x.box i).fst, (t i).toOrderHom (x.box i).snd),
    ((s i).toOrderHom.monotone (x.box i).fst_le_snd).trans (h i _)⟩, x.labels, x.zero_notMem⟩
  monotone' _ _ hxy := ⟨fun i => ⟨(s i).toOrderHom.monotone (hxy.1 i).1,
    (t i).toOrderHom.monotone (hxy.1 i).2⟩, hxy.2⟩

variable {n j : ℕ} {i : Fin n}

variable (n j) in
/-- A degeneracy of a step in the first direction of the cells. -/
abbrev cellDegeneracy (e : Fin 2) :
    (cellIndexFunctor j n).obj (⦋2⦌, ⦋0⦌) ⟶ (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌) :=
  (cellIndexFunctor j n).map (Prod.mkHom (SimplexCategory.σ e) (𝟙 _))

/-- The two degeneracies only differ in the first direction of the cells. -/
theorem cellDegeneracy_of_ne (h : (i : ℕ) + 1 ≠ j) :
    cellDegeneracy n j 0 i = cellDegeneracy n j 1 i := by
  let P (G : SimplexCategory × SimplexCategory ⥤ SimplexCategory) : Prop :=
    G.map (Prod.mkHom (SimplexCategory.σ 0) (𝟙 _) : (⦋2⦌, ⦋0⦌) ⟶ (⦋1⦌, ⦋0⦌)) =
      G.map (Prod.mkHom (SimplexCategory.σ 1) (𝟙 _) : (⦋2⦌, ⦋0⦌) ⟶ (⦋1⦌, ⦋0⦌))
  change P (if _ then _ else _)
  rw [if_neg h]
  split_ifs <;> rfl

/-- Where the two degeneracies differ, one is constant up to there and the other one from there. -/
theorem cellDegeneracy_eq_or (v) :
    (cellDegeneracy n j 0 i).toOrderHom v = (cellDegeneracy n j 1 i).toOrderHom v ∨
      (∀ u ≤ v, (cellDegeneracy n j 0 i).toOrderHom u = ⊥) ∧
        ∀ u ≥ v, (cellDegeneracy n j 1 i).toOrderHom u = ⊤ := by
  obtain rfl | h := eq_or_ne ((i : ℕ) + 1) j
  · revert v
    let P (G : SimplexCategory × SimplexCategory ⥤ SimplexCategory) : Prop := ∀ v,
      (G.map (Prod.mkHom (SimplexCategory.σ 0) (𝟙 _) : (⦋2⦌, ⦋0⦌) ⟶ (⦋1⦌, ⦋0⦌))).toOrderHom v =
        (G.map (Prod.mkHom (SimplexCategory.σ 1) (𝟙 _) : (⦋2⦌, ⦋0⦌) ⟶ (⦋1⦌, ⦋0⦌))).toOrderHom v ∨
      (∀ u ≤ v, (G.map (Prod.mkHom (SimplexCategory.σ 0) (𝟙 _) :
        (⦋2⦌, ⦋0⦌) ⟶ (⦋1⦌, ⦋0⦌))).toOrderHom u = ⊥) ∧
        ∀ u ≥ v, (G.map (Prod.mkHom (SimplexCategory.σ 1) (𝟙 _) :
          (⦋2⦌, ⦋0⦌) ⟶ (⦋1⦌, ⦋0⦌))).toOrderHom u = ⊤
    change P (if _ then _ else _)
    rw [if_neg (by omega), if_pos rfl]
    exact (by decide : ∀ v : Fin 3, Fin.predAbove (0 : Fin 2) v = Fin.predAbove (1 : Fin 2) v ∨
      (∀ u ≤ v, Fin.predAbove (0 : Fin 2) u = 0) ∧ ∀ u ≥ v, Fin.predAbove (1 : Fin 2) u = 1)
  · exact .inl (by rw [cellDegeneracy_of_ne h])

theorem cellDegeneracy_le (i : Fin n) (v) :
    (cellDegeneracy n j 0 i).toOrderHom v ≤ (cellDegeneracy n j 1 i).toOrderHom v := by
  obtain h | h := cellDegeneracy_eq_or v
  · exact h.le
  · exact (h.1 v le_rfl).trans_le bot_le

/-- Single cells have no steps after the first direction of the cells. -/
theorem subsingleton_cellIndexFunctor_of_le (a : SimplexCategory) (h : j ≤ i) :
    Subsingleton (Fin (((cellIndexFunctor j n).obj (a, ⦋0⦌) i).len + 1)) := by
  let P (G : SimplexCategory × SimplexCategory ⥤ SimplexCategory) : Prop :=
    Subsingleton (Fin ((G.obj (a, ⦋0⦌)).len + 1))
  change P (if _ then _ else _)
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs <;> exact inferInstanceAs (Subsingleton (Fin 1))

/-- **A span is the composite of its two legs**: the triangle on `G ← M = M` and `M = M → G'`. -/
theorem isSpanDiagram_spread {m : ℕ} {R : Type} [SmallCategory R] {S : Set R}
    {F : (SpanShape m ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌)))ᵒᵖ × R ⥤ SSet.{0}}
    (hF : IsSpanDiagram S m _ F) :
    IsSpanDiagram S m ((cellIndexFunctor j n).obj (⦋2⦌, ⦋0⦌))
      ((SpanShape.spread _ _ (cellDegeneracy_le (j := j))).monotone.functor.op.prod (𝟭 R) ⋙ F) := by
  let s := cellDegeneracy n j 0
  let t := cellDegeneracy n j 1
  let T := SpanShape.spread (m := m) s t cellDegeneracy_le
  have box {x y : SpanShape m ((cellIndexFunctor j n).obj (⦋2⦌, ⦋0⦌))} {i : Fin n}
      (h : y.box i = x.box i) : (T y).box i = (T x).box i :=
    NonemptyInterval.ext (Prod.ext
      (congrArg (fun I : NonemptyInterval _ => (s i).toOrderHom I.fst) h)
      (congrArg (fun I : NonemptyInterval _ => (t i).toOrderHom I.snd) h))
  refine ⟨fun r => ⟨fun _ => (hF.1 r).kanComplex _, fun {i x y z w} c hy hz hwy hwz => ?_,
    fun {i x y} h hi hb hl => ?_, fun x U hU => (hF.1 r).isWeakEquivalence_lift (T x) U hU⟩,
    fun r hr _ => hF.2 r hr _⟩
  · obtain h | ⟨h₁, h₂⟩ := cellDegeneracy_eq_or (j := j) (w.box i).fst
    · have h' := h.trans (congrArg (t i).toOrderHom c.place)
      exact (hF.1 r).isHomotopyPullback (i := i) (x := T x) (y := T y) (z := T z) (w := T w)
        { left_fst := congrArg (s i).toOrderHom c.left_fst
          left_snd := (congrArg (t i).toOrderHom c.left_snd).trans h.symm
          right_fst := (congrArg (s i).toOrderHom (c.right_fst.trans c.place.symm)).trans h'
          right_snd := congrArg (t i).toOrderHom c.right_snd
          place := h'
          others := fun _ h =>
            ⟨box (c.others _ h).1, box (c.others _ h).2.1, box (c.others _ h).2.2⟩
          labels := c.labels } _ _ _ _
    · have key {X Y Z W : SpanShape m ((cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌))} (hY : Y ≤ X)
          (hZ : Z ≤ X) (hWY : W ≤ Y) (hWZ : W ≤ Z) (h : X ≤ W) : IsHomotopyPullback
            ((Prod.sectL _ r ⋙ F).map (homOfLE hY).op) ((Prod.sectL _ r ⋙ F).map (homOfLE hZ).op)
            ((Prod.sectL _ r ⋙ F).map (homOfLE hWY).op)
            ((Prod.sectL _ r ⋙ F).map (homOfLE hWZ).op) := by
        obtain rfl := le_antisymm (h.trans hWY) hY
        obtain rfl := le_antisymm (h.trans hWZ) hZ
        obtain rfl := le_antisymm hWZ h
        have := (hF.1 r).kanComplex (op W)
        have e : (Prod.sectL _ r ⋙ F).map (homOfLE hY).op = 𝟙 _ := CategoryTheory.Functor.map_id _ _
        rw [e]
        exact isHomotopyPullback_id_left _
      refine key _ _ _ _ ⟨fun i' => ?_, c.labels.2.2.ge⟩
      obtain rfl | hi := eq_or_ne i' i
      · exact ⟨(h₁ _ le_rfl).trans_le bot_le, le_top.trans_eq (h₂ _ c.place.le).symm⟩
      · exact (box (c.others i' hi).2.2).ge
  · obtain hij | hij := eq_or_ne ((i : ℕ) + 1) j
    · obtain rfl : x = y := by
        refine SpanShape.ext (funext fun i' => ?_) hl.symm
        obtain h' | rfl | h' := lt_trichotomy i' i
        · exact (hb i' h').symm
        · have h' := (y.box i').fst_le_snd
          exact NonemptyInterval.ext (Prod.ext
            (le_antisymm (h.1 i').1 ((h'.trans (h.1 i').2).trans hi.ge))
            (le_antisymm (hi.ge.trans ((h.1 i').1.trans h')) (h.1 i').2))
        · have := subsingleton_cellIndexFunctor_of_le (n := n) (j := j) ⦋2⦌ (i := i') (by omega)
          exact NonemptyInterval.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
      have e : (Prod.sectL _ r ⋙ F).map (𝟙 (op (T x))) = 𝟙 _ := CategoryTheory.Functor.map_id _ _
      exact e ▸ isWeakEquivalence_id _
    · have e : s i = t i := cellDegeneracy_of_ne hij
      exact (hF.1 r).isWeakEquivalence (i := i) (x := T x) (y := T y) _
        ((congrArg (s i).toOrderHom hi).trans (congrArg (SimplexCategory.Hom.toOrderHom · _) e))
        (fun i' h' => box (hb i' h')) hl

end HigherCat
