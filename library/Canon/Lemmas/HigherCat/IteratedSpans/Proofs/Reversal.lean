import Canon.CobordismGeneral.Values.Proofs.Reverse.Duals
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.HigherCat.IteratedSpans.Basic

/-!
# Iterated spans read backwards

A span read backwards is a span, so the iterated spans are those read backwards in one direction.
This exchanges the left and the right adjoints of morphisms.

## Main definitions and results

* `HigherCat.SpanShape.reverse i`: the shapes with the intervals in direction `i` turned around.
* `HigherCat.spansReverse`: iterated spans read backwards in direction `i`.
* `HigherCat.exists_isAdjunctionCell_spans_exchange`: the exchange of adjoints.
-/

open CategoryTheory Simplicial Opposite Supplements HigherCat.Bridge CobordismLow.DimensionTwo
  CobordismGeneral.Values

namespace HigherCat

noncomputable section

variable {n : ℕ}

namespace SpanShape

variable {m : ℕ} {k : Fin n → SimplexCategory} (i : Fin n)

/-- The shapes with the intervals in direction `i` turned around. -/
def reverse : SpanShape m k →o SpanShape m k where
  toFun x := ⟨Function.update x.box i ⟨((x.box i).snd.rev, (x.box i).fst.rev),
    Fin.rev_le_rev.2 (x.box i).fst_le_snd⟩, x.labels, x.zero_notMem⟩
  monotone' x y h := ⟨fun l => by
    rcases eq_or_ne l i with rfl | hl
    · simpa using ⟨Fin.rev_le_rev.2 (h.1 l).2, Fin.rev_le_rev.2 (h.1 l).1⟩
    · simpa [hl] using h.1 l, h.2⟩

theorem reverse_box_self (x : SpanShape m k) : (reverse i x).box i =
    ⟨((x.box i).snd.rev, (x.box i).fst.rev), Fin.rev_le_rev.2 (x.box i).fst_le_snd⟩ :=
  Function.update_self ..

variable {i} in
theorem reverse_box_of_ne {l : Fin n} (hl : l ≠ i) (x : SpanShape m k) :
    (reverse i x).box l = x.box l :=
  Function.update_of_ne hl ..

/-- A shape that is cut is also cut when it is turned around. -/
theorem IsCut.reverse {x y z w : SpanShape m k} (h : IsCut i x y z w) :
    IsCut i (SpanShape.reverse i x) (SpanShape.reverse i z) (SpanShape.reverse i y)
      (SpanShape.reverse i w) where
  left_fst := by simp [reverse_box_self, h.right_snd]
  left_snd := by simp [reverse_box_self, h.right_fst]
  right_fst := by simp [reverse_box_self, h.left_snd]
  right_snd := by simp [reverse_box_self, h.left_fst]
  place := by simp [reverse_box_self, h.place]
  others l hl := by
    simpa [reverse_box_of_ne hl] using ⟨(h.others l hl).2.1, (h.others l hl).1, (h.others l hl).2.2⟩
  labels := ⟨h.labels.2.1, h.labels.1, h.labels.2.2⟩

variable {i} in
/-- The cuts in the other directions stay the same. -/
theorem IsCut.reverse_of_ne {l : Fin n} (hl : l ≠ i) {x y z w : SpanShape m k}
    (h : IsCut l x y z w) : IsCut l (SpanShape.reverse i x) (SpanShape.reverse i y)
      (SpanShape.reverse i z) (SpanShape.reverse i w) where
  left_fst := by simpa [reverse_box_of_ne hl] using h.left_fst
  left_snd := by simpa [reverse_box_of_ne hl] using h.left_snd
  right_fst := by simpa [reverse_box_of_ne hl] using h.right_fst
  right_snd := by simpa [reverse_box_of_ne hl] using h.right_snd
  place := by simpa [reverse_box_of_ne hl] using h.place
  others l' hl' := by
    rcases eq_or_ne l' i with rfl | hi
    · simp [reverse_box_self, h.others l' hl']
    · simpa [reverse_box_of_ne hi] using h.others l' hl'
  labels := h.labels

variable {m m' : SegalGamma} {k' : Fin n → SimplexCategory}

/-- Turning around is natural. -/
theorem map_comp_reverse (g : m ⟶ m') (h : k' ⟶ k) :
    (map g (revMap i h)).comp (reverse i) = (reverse i).comp (map g h) := by
  refine OrderHom.ext _ _ (funext fun x => SpanShape.ext (funext fun l => ?_) rfl)
  change ((reverse i x).box l).map (revMap i h l).toOrderHom = (reverse i (map g h x)).box l
  rcases eq_or_ne l i with rfl | hl
  · rw [reverse_box_self, reverse_box_self, revMap_self]
    exact NonemptyInterval.ext (Prod.ext (congrArg (fun v => ((h l).toOrderHom v).rev)
      (Fin.rev_rev _)) (congrArg (fun v => ((h l).toOrderHom v).rev) (Fin.rev_rev _)))
  · rw [reverse_box_of_ne hl, reverse_box_of_ne hl, revMap_of_ne i h hl]
    rfl

/-- Turning around changes nothing where there are no steps. -/
theorem reverse_eq_id (hk : Subsingleton (Fin ((k i).len + 1))) :
    (reverse i : SpanShape m k →o SpanShape m k) = .id := by
  refine OrderHom.ext _ _ (funext fun x => SpanShape.ext (funext fun l => ?_) rfl)
  rcases eq_or_ne l i with rfl | hl
  · exact NonemptyInterval.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))
  · exact reverse_box_of_ne hl x

end SpanShape

/-- A family of grids of iterated spans read backwards is one. -/
theorem IsSpanFamily.reverse {m : ℕ} {k : Fin n → SimplexCategory}
    {F : (SpanShape m k)ᵒᵖ ⥤ SSet.{0}} (hF : IsSpanFamily F) (i : Fin n) :
    IsSpanFamily ((SpanShape.reverse i).monotone.functor.op ⋙ F) where
  kanComplex _ := hF.kanComplex _
  isHomotopyPullback {l _ _ _ _} c hy hz hwy hwz := by
    rcases eq_or_ne l i with rfl | hl
    · exact (CobordismSingularities.Pullback.isHomotopyPullback_flip_iff _ _ _ _).1
        (hF.isHomotopyPullback c.reverse _ _ _ _)
    · exact hF.isHomotopyPullback (c.reverse_of_ne hl) _ _ _ _
  isWeakEquivalence {l x y} _ hi hj hl := by
    have hb (j) (e : y.box j = x.box j) :
        (SpanShape.reverse i y).box j = (SpanShape.reverse i x).box j := by
      rcases eq_or_ne j i with rfl | h
      · simp [SpanShape.reverse_box_self, e]
      · simp [SpanShape.reverse_box_of_ne h, e]
    refine hF.isWeakEquivalence (i := l) _ ?_ (fun j h => hb j (hj j h)) hl
    rcases eq_or_ne l i with rfl | h
    · simp [SpanShape.reverse_box_self, hi]
    · simp [SpanShape.reverse_box_of_ne h, hi]
  isWeakEquivalence_lift x U hU := hF.isWeakEquivalence_lift (SpanShape.reverse i x) U hU

variable {R : Type} [SmallCategory R] (S : Set R)

/-- Restriction of diagrams along equal maps of shapes. -/
theorem restrict_congr {m m' : ℕ} {k k' : Fin n → SimplexCategory}
    {s t : SpanShape m' k' →o SpanShape m k} (e : s = t)
    (hs : ∀ F, IsSpanDiagram S m k F →
      IsSpanDiagram S m' k' (s.monotone.functor.op.prod (𝟭 R) ⋙ F)) :
    EquivalenceCategory.restrict (s.monotone.functor.op.prod (𝟭 R)) hs =
      EquivalenceCategory.restrict (t.monotone.functor.op.prod (𝟭 R)) (e ▸ hs) := by
  subst e
  rfl

variable (i : Fin n) (m : SegalGamma)

/-- Diagrams of grids of iterated spans read backwards. -/
def spanReverse (k : Fin n → SimplexCategory) :
    EquivalenceCategory (IsSpanDiagram S m k) ⥤ EquivalenceCategory (IsSpanDiagram S m k) :=
  EquivalenceCategory.restrict ((SpanShape.reverse i).monotone.functor.op.prod (𝟭 R)) fun _ hF =>
    ⟨fun r => (hF.1 r).reverse i, fun r hr _ => hF.2 r hr _⟩

/-- Reading backwards is natural. -/
theorem spanReindex_comp_spanReverse {k k' : Fin n → SimplexCategory} (h : k' ⟶ k) :
    spanReindex S (𝟙 m) (revMap i h) ⋙ spanReverse S i m k' =
      spanReverse S i m k ⋙ spanReindex S (𝟙 m) h :=
  restrict_congr S (SpanShape.map_comp_reverse i (𝟙 m) h)
    fun F hF => ((spanReindex S (𝟙 m) (revMap i h) ⋙ spanReverse S i m k').obj ⟨F, hF⟩).property

/-- **Iterated spans read backwards** in direction `i` are iterated spans. -/
def spansReverse : (revDirections i).op ⋙ (spans n S).obj m ⟶ (spans n S).obj m where
  app k := kanReplacement.map (nerveMap (spanReverse S i m k.unop))
  naturality k _ h := (kanReplacement.map_comp _ _).symm.trans <|
    (congrArg (fun F => kanReplacement.map (nerveMap F))
      (spanReindex_comp_spanReverse S i m h.unop)).trans <|
        kanReplacement.map_comp (nerveMap (spanReverse S i m k.unop))
          (nerveMap (spanReindex S (𝟙 m) h.unop))

/-- Reading backwards changes nothing where there are no steps. -/
theorem spansReverse_app (k : Fin n → SimplexCategory) (hk : Subsingleton (Fin ((k i).len + 1))) :
    (spansReverse S i m).app (op k) = 𝟙 _ :=
  (congrArg (fun F => kanReplacement.map (nerveMap F)) (restrict_congr S
    (SpanShape.reverse_eq_id i hk) fun F hF => ((spanReverse S i m k).obj ⟨F, hF⟩).property)).trans
    (kanReplacement.map_id _)

/-- **In the cells of iterated spans the two sides of an adjunction can be exchanged**: the next
morphisms, read backwards, make a left adjoint of the right one. -/
theorem exists_isAdjunctionCell_spans_exchange {j : ℕ} (hj : j < n)
    (hrows : ∀ a, IsSegalSpace ((((spans n S).obj m).cells j).obj a))
    (hcols : ∀ b, IsSegalSpace (((spans n S).obj m).cells j ⋙ (evaluation _ _).obj b))
    (hc : IsCompleteSegalSpace ((((spans n S).obj m).cells j) _⦋2⦌))
    {z : levelPoint (((spans n S).obj m).cells j) 4}
    (hz : AdmitsAdjoints.IsAdjunctionCell (((spans n S).obj m).cells j) z) :
    ∃ ω : levelPoint (((spans n S).obj m).cells j) 4,
      AdmitsAdjoints.IsAdjunctionCell (((spans n S).obj m).cells j) ω ∧
      SSet.π₀.mk (edgeOf _ ω 1 2) = SSet.π₀.mk (edgeOf _ z 2 3) ∧
      SSet.π₀.mk (edgeOf _ ω 2 3) = SSet.π₀.mk (edgeOf _ z 1 2) := by
  obtain ⟨ω, hω, h₁, h₂⟩ := exists_isAdjunctionCell_revSecond hrows hcols hc hz
  let φ := (cellsRevSecondIso ⟨j, hj⟩ ((spans n S).obj m) rfl).inv ≫
    HigherCat.Bridge.cellsMap j (spansReverse S ⟨j, hj⟩ m)
  -- the map fixes the morphisms
  have hφ : (φ.app (op ⦋1⦌)).app (op ⦋0⦌) = 𝟙 _ := by
    have e : (cellIndexFunctor j n).obj (⦋1⦌, ⦋0⦌) ⟨j, hj⟩ = ⦋0⦌ := by
      change (ite _ _ _ : SimplexCategory × SimplexCategory ⥤ SimplexCategory).obj _ = _
      rw [if_neg (by simp), if_neg (by simp), if_pos rfl]
      rfl
    refine (Category.id_comp _).trans (spansReverse_app S ⟨j, hj⟩ m _ ?_)
    have h : ∀ a, a = ⦋0⦌ → Subsingleton (Fin (a.len + 1)) := by
      rintro _ rfl
      exact inferInstanceAs (Subsingleton (Fin 1))
    exact h _ e
  have key (i l : Fin 5) : edgeOf _ (mapPoint φ ω) i l = edgeOf _ ω i l :=
    (edgeOf_map φ ω i l).trans (congrArg (fun f => f.app (op ⦋0⦌) (edgeOf _ ω i l)) hφ)
  exact ⟨mapPoint φ ω, UnitCounitCell.map φ hω, (congrArg SSet.π₀.mk (key 1 2)).trans h₁,
    (congrArg SSet.π₀.mk (key 2 3)).trans h₂⟩

end

end HigherCat
