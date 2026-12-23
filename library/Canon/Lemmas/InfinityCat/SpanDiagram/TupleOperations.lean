import Canon.Lemmas.InfinityCat.SpanDiagram.Tuples

/-!
# Standard maps of tuples

The constant tuples, with their folds, and the inert map from a tuple to one of its entries.

## Main definitions and results

* `InfinityCat.PointedTuple.constant n`: the tuple of `n` equal entries, contravariant in the entry.
* `InfinityCat.PointedTuple.inert X i`: the inert map to the entry at `i`.
* `InfinityCat.PointedTuple.fold n Y`: the map which sends all points to one.
-/

universe v w

open CategoryTheory Opposite

namespace InfinityCat.PointedTuple

variable {C : Type w} [Category.{v} C]

/-- A map of tuples on an entry. -/
theorem comp_map {X Y Z : PointedTuple C} (f : X ⟶ Y) (g : Y ⟶ Z) {i j k}
    (hf : f.index i = some j) (hg : g.index j = some k) (h : (f ≫ g).index i = some k) :
    (f ≫ g).map i k h = g.map j k hg ≫ f.map i j hf :=
  Hom.comp_map f g hf hg h

/-- The positions of a composite. -/
theorem comp_index {X Y Z : PointedTuple C} (f : X ⟶ Y) (g : Y ⟶ Z) (i : Fin X.index.card) :
    (f ≫ g).index i = (f.index i).bind g.index :=
  rfl

/-- The tuple of `n` equal entries: a map of entries gives the map back with fixed positions. -/
def constant (n : ℕ) : Cᵒᵖ ⥤ PointedTuple C where
  obj Y := ⟨FinPtd.of n, fun _ => Y.unop⟩
  map f := ⟨some, fun _ _ _ => f.unop⟩
  map_id Y := Hom.ext' rfl fun _ _ _ _ => rfl
  map_comp {X Y Z} f g := Hom.ext' rfl fun i j h h' => by
    refine Eq.trans ?_ (comp_map (X := ⟨FinPtd.of n, fun _ => X.unop⟩)
      (Y := ⟨FinPtd.of n, fun _ => Y.unop⟩) (Z := ⟨FinPtd.of n, fun _ => Z.unop⟩)
      ⟨some, fun _ _ _ => f.unop⟩ ⟨some, fun _ _ _ => g.unop⟩ (j := i) rfl h h').symm
    rfl

/-- The inert map to an entry. -/
def inert (X : PointedTuple C) (i : Fin X.index.card) :
    X ⟶ (constant 1).obj (op (X.obj i)) where
  index i' := if i' = i then some (0 : Fin 1) else none
  map i' j h := eqToHom (congrArg X.obj (show i = i' from
    Decidable.byContradiction fun hne => by simp [Ne.symm hne] at h))

/-- The map which sends all points to one. -/
def fold (n : ℕ) (Y : C) : (constant n).obj (op Y) ⟶ (constant 1).obj (op Y) :=
  ⟨fun _ => some (0 : Fin 1), fun _ _ _ => 𝟙 Y⟩

/-- Folds commute with maps of entries. -/
theorem fold_natural (n : ℕ) {Y' Y : C} (f : Y' ⟶ Y) :
    fold n Y ≫ (constant 1).map f.op = (constant n).map f.op ≫ fold n Y' :=
  Hom.ext' rfl fun i j h h' => by
    rw [comp_map (fold n Y) ((constant 1).map f.op) (j := (0 : Fin 1)) rfl h h,
      comp_map ((constant n).map f.op) (fold n Y') (j := i) rfl h' h']
    exact (Category.comp_id f).trans (Category.id_comp f).symm

/-- Inert maps commute with maps of tuples that fix the position. -/
theorem inert_natural {X X' : PointedTuple C} (b : X ⟶ X') {i : Fin X.index.card}
    {j : Fin X'.index.card} (hb : b.index i = some j)
    (hu : ∀ i', b.index i' = some j → i' = i) :
    inert X i ≫ (constant 1).map (b.map i j hb).op = b ≫ inert X' j := by
  refine Hom.ext' (funext fun i' => ?_) fun i' l h h' => ?_
  · rw [comp_index, comp_index]
    by_cases hi : i' = i
    · subst hi
      simp [inert, hb, constant]
    · have hne : ∀ x, b.index i' = some x → x ≠ j := fun x hx hxj => hi (hu i' (hxj ▸ hx))
      rcases hbi : b.index i' with _ | x
      · simp [inert, hi]
      · simp [inert, hi, hne x hbi]
  · have hi : i' = i := by
      by_contra hne
      simp [comp_index, inert, hne] at h
    subst hi
    rw [comp_map (inert X i') _ (j := (0 : Fin 1)) (k := l) (if_pos rfl)
      (congrArg some (Fin.fin_one_eq_zero l).symm) h,
      comp_map b (inert X' j) (k := l) hb ((if_pos rfl).trans (congrArg some
        (Fin.fin_one_eq_zero l).symm)) h']
    simp [inert, constant]

end InfinityCat.PointedTuple
