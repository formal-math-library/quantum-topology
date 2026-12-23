import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.IteratedSpans.Invariance
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.Zigzag

/-!
# Iterated spans are globular

A grid of iterated spans with a single place in one direction has in the later directions the same
value at every box.  So it does not depend on the numbers of steps there.

## Main result

* `HigherCat.isEssentiallyConstant_spans`
-/

open CategoryTheory Simplicial Opposite Supplements
open FurtherProofs.MultifusionClassification (isWeakEquivalence_nerveMap_of_zigzag)

namespace HigherCat

variable {n : ℕ}

namespace SpanShape

variable {m : ℕ} {k : Fin n → SimplexCategory}

/-- A shape with the largest interval in each direction after `i`. -/
def fill (i : Fin n) : SpanShape m k →o SpanShape m k where
  toFun x := ⟨fun j => if i < j then ⊤ else x.box j, x.labels, x.zero_notMem⟩
  monotone' x y h := ⟨fun j => by
    dsimp only
    split_ifs
    exacts [le_rfl, h.1 j], h.2⟩

theorem fill_box {i j : Fin n} (h : j ≤ i) (x : SpanShape m k) : (fill i x).box j = x.box j :=
  if_neg h.not_gt

theorem le_fill {i : Fin n} {x y : SpanShape m k} (h : ∀ j ≤ i, x.box j ≤ y.box j)
    (hl : x.labels ⊆ y.labels) : x ≤ fill i y :=
  ⟨fun j => by
    change x.box j ≤ if i < j then ⊤ else y.box j
    split_ifs with hj
    exacts [le_top, h j (not_lt.1 hj)], hl⟩

end SpanShape

theorem IsSpanFamily.isWeakEquivalence_fill {m : ℕ} {k : Fin n → SimplexCategory}
    {F : (SpanShape m k)ᵒᵖ ⥤ SSet.{0}} (hF : IsSpanFamily F) {i : Fin n} (hi : k i = ⦋0⦌)
    {x y : SpanShape m k} (h : y ≤ SpanShape.fill i x) (hj : ∀ j < i, y.box j = x.box j)
    (hl : y.labels = x.labels) : IsWeakEquivalence (F.map (homOfLE h).op) :=
  hF.isWeakEquivalence (i := i) h
    (have : Subsingleton (Fin ((k i).len + 1)) := by
      rw [hi]
      exact inferInstanceAs (Subsingleton (Fin 1))
    Subsingleton.elim _ _)
    (fun j h' => (hj j h').trans (SpanShape.fill_box h'.le x).symm) hl

variable {m : SegalGamma} {k k' : Fin n → SimplexCategory} {R : Type} [SmallCategory R] (S : Set R)

theorem isWeakEquivalence_shapeHom {i : Fin n} (hi : k i = ⦋0⦌)
    {s : SpanShape m k →o SpanShape m k} (h : s ≤ SpanShape.fill i)
    (hj : ∀ x, ∀ j < i, (s x).box j = x.box j) (hl : ∀ x, (s x).labels = x.labels)
    {F : (SpanShape m k)ᵒᵖ × R ⥤ SSet.{0}} (hF : IsSpanDiagram S m k F) (x) :
    IsWeakEquivalence (((shapeHom h).app F).app x) :=
  (hF.1 x.2).isWeakEquivalence_fill hi (h x.1.unop) (hj _) (hl _)

/-- The values of a grid with a single place in direction `i` at the largest boxes in the later
directions. -/
def spanFill {i : Fin n} (hi : k i = ⦋0⦌) :
    EquivalenceCategory (IsSpanDiagram S m k) ⥤ EquivalenceCategory (IsSpanDiagram S m k) :=
  EquivalenceCategory.restrict ((SpanShape.fill i).monotone.functor.op.prod (𝟭 R)) fun F hF =>
    (isSpanDiagram_iff ((shapeHom (s := .id) fun _ =>
        SpanShape.le_fill (fun _ _ => le_rfl) subset_rfl).app F)
      (isWeakEquivalence_shapeHom S hi _ (fun _ _ _ => rfl) (fun _ => rfl) hF)
      (fun x => (hF.1 x.2).kanComplex _) fun x => (hF.1 x.2).kanComplex _).2 hF

/-- Maps of the later directions of a grid with a single place in direction `i` that have a section
change nothing. -/
theorem isWeakEquivalence_nerveMap_spanReindex {i : Fin n} (hi : k' i = ⦋0⦌) (h : k' ⟶ k)
    (s : k ⟶ k') (hs : s ≫ h = 𝟙 k) (hj : ∀ j ≤ i, (h ≫ s) j = 𝟙 _) :
    IsWeakEquivalence (nerveMap (spanReindex S (𝟙 m) h)) := by
  have hbox (x : SpanShape m k') {j : Fin n} (h' : j ≤ i) :
      (SpanShape.map (𝟙 m) (h ≫ s) x).box j = x.box j := by
    change (x.box j).map ((h ≫ s) j).toOrderHom = _
    rw [hj j h']
    rfl
  refine isWeakEquivalence_nerveMap_of_zigzag _ (spanReindex S (𝟙 m) s) ?_
    (.of_inv_hom (j₂ := spanFill S hi) ?_ ?_)
  · change Zigzag (spanReindex S (𝟙 m) (s ≫ h)) _
    rw [hs]
    exact .refl _
  · exact EquivalenceCategory.liftHom (F := spanFill S hi)
      (G := spanReindex S (𝟙 m) (h ≫ s)) (Functor.whiskerLeft (EquivalenceCategory.forget _)
        (shapeHom fun x => SpanShape.le_fill (fun _ h' => (hbox x h').le) subset_rfl))
      fun F => isWeakEquivalence_shapeHom S hi _ (fun x _ h' => hbox x h'.le) (fun _ => rfl)
        F.property
  · exact EquivalenceCategory.liftHom (F := spanFill S hi) (G := 𝟭 _)
      (Functor.whiskerLeft (EquivalenceCategory.forget _)
        (shapeHom (s := .id) fun _ => SpanShape.le_fill (fun _ _ => le_rfl) subset_rfl))
      fun F => isWeakEquivalence_shapeHom S hi _ (fun _ _ _ => rfl) (fun _ => rfl) F.property

/-- The freezing functor does nothing in the directions up to `i`. -/
theorem freezeFunctor_map_apply {i j : Fin n} (h : j ≤ i) (k : Fin n → SimplexCategory)
    {l : Fin n → SimplexCategory} (e : l ⟶ l) : (freezeFunctor i k).map e j = 𝟙 _ := by
  have key (F : (Fin n → SimplexCategory) ⥤ SimplexCategory) {a : SimplexCategory}
      (hF : F = (Functor.const _).obj a) : F.map e = 𝟙 _ := by
    subst hF
    rfl
  obtain h' | rfl := h.lt_or_eq
  · exact key _ (if_pos h')
  · exact key _ ((if_neg (lt_irrefl _)).trans (if_pos rfl))

/-- **Iterated spans are globular**: with a single place in direction `i` they do not depend on the
later directions. -/
theorem isEssentiallyConstant_spans (m : SegalGamma) (i : Fin n) (k : Fin n → SimplexCategory) :
    IsEssentiallyConstant ((freezeFunctor i k).op ⋙ (spans n S).obj m) := by
  intro l
  let s : zeroIndex n ⟶ l := fun j => SimplexCategory.const ⦋0⦌ (l j) 0
  have h := isWeakEquivalence_nerveMap_spanReindex S (m := m) (i := i)
    (k' := (freezeFunctor i k).obj l) ?_ ((freezeFunctor i k).map (toZero l))
    ((freezeFunctor i k).map s) ?_ fun j hj => ?_
  · have e := kanReplacementUnit.naturality
      (nerveMap (spanReindex S (𝟙 m) ((freezeFunctor i k).map (toZero l))))
    exact (isWeakEquivalence_kanReplacementUnit_app _).of_comp_left
      (e ▸ h.comp (isWeakEquivalence_kanReplacementUnit_app _))
  · change (ite _ _ _ : (Fin n → SimplexCategory) ⥤ SimplexCategory).obj l = _
    rw [if_neg (lt_irrefl i), if_pos rfl]
    rfl
  · rw [← Functor.map_comp, hom_zeroIndex_ext (s ≫ toZero l) (𝟙 _), CategoryTheory.Functor.map_id]
  · rw [← Functor.map_comp]
    exact freezeFunctor_map_apply hj k _

end HigherCat
