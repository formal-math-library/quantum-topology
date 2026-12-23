/-
Young diagrams in the shape of a hook, and the diagrams one box away from them.
-/
import Canon.KazhdanWenzl.BoxRule
import Canon.Lemmas.BoxRule.YoungDiagram
import Canon.Lemmas.Young.Covers

/-!
# Hooks

* `YoungDiagram.hookShape a b`: the hook with `a` boxes to the right of its corner and `b` boxes
  below it, so the row `[a + 1]` for `b = 0` and the column `[1 ^ (b + 1)]` for `a = 0`.
* `TubaWenzl.adjacent_hookShape_cases`: the diagrams one box away from a hook.
* `TubaWenzl.hookShape_mem_orthogonalLabels`: the hooks in an orthogonal label set.
-/

namespace YoungDiagram

/-- The hook with `a` boxes to the right of its corner and `b` boxes below it. -/
def hookShape (a b : ℕ) : YoungDiagram where
  cells := {0} ×ˢ Finset.range (a + 1) ∪ Finset.range (b + 1) ×ˢ {0}
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hle hmem
    simp only [Finset.coe_union, Finset.coe_product, Finset.coe_singleton, Finset.coe_range,
      Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iio] at hmem ⊢
    obtain ⟨h1, h2⟩ := Prod.mk_le_mk.mp hle
    omega

/-- The cells of a hook. -/
theorem mem_hookShape {a b i j : ℕ} :
    (i, j) ∈ hookShape a b ↔ i = 0 ∧ j ≤ a ∨ j = 0 ∧ i ≤ b := by
  rw [← mem_cells]
  simp only [hookShape, Finset.mem_union, Finset.mem_product, Finset.mem_singleton,
    Finset.mem_range]
  omega

/-- The first row of a hook has `a + 1` boxes. -/
theorem rowLen_zero_hookShape (a b : ℕ) : (hookShape a b).rowLen 0 = a + 1 :=
  rowLen_eq_succ (mem_hookShape.2 (by omega)) fun h => by have := mem_hookShape.1 h; omega

/-- The first column of a hook has `b + 1` boxes. -/
theorem colLen_zero_hookShape (a b : ℕ) : (hookShape a b).colLen 0 = b + 1 :=
  colLen_eq_succ (mem_hookShape.2 (by omega)) fun h => by have := mem_hookShape.1 h; omega

/-- The second row of a hook has one box exactly if `b` is positive. -/
theorem rowLen_one_hookShape (a b : ℕ) : (hookShape a b).rowLen 1 = min b 1 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact rowLen_eq_zero fun h => by have := mem_hookShape.1 h; omega
  · rw [Nat.min_eq_right hb]
    exact rowLen_eq_succ (mem_hookShape.2 (by omega)) fun h => by
      have := mem_hookShape.1 h; omega

/-- The second column of a hook has one box exactly if `a` is positive. -/
theorem colLen_one_hookShape (a b : ℕ) : (hookShape a b).colLen 1 = min a 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact colLen_eq_zero fun h => by have := mem_hookShape.1 h; omega
  · rw [Nat.min_eq_right ha]
    exact colLen_eq_succ (mem_hookShape.2 (by omega)) fun h => by
      have := mem_hookShape.1 h; omega

/-- A hook has `a + b + 1` boxes. -/
theorem card_hookShape (a b : ℕ) : (hookShape a b).card = a + b + 1 := by
  have h : ({0} ×ˢ Finset.range (a + 1) ∩ Finset.range (b + 1) ×ˢ {0} : Finset (ℕ × ℕ)) =
      {(0, 0)} := by
    ext ⟨i, j⟩
    simp only [Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, Finset.mem_range,
      Prod.mk.injEq]
    omega
  have := Finset.card_union_add_card_inter ({0} ×ˢ Finset.range (a + 1))
    (Finset.range (b + 1) ×ˢ ({0} : Finset ℕ))
  simp only [h, Finset.card_product, Finset.card_singleton, Finset.card_range] at this
  simp only [YoungDiagram.card, hookShape]
  omega

/-- Hooks grow with both of their arms. -/
theorem hookShape_le_hookShape {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') :
    hookShape a b ≤ hookShape a' b' := fun ⟨i, j⟩ h => by
  have := mem_hookShape.1 h
  exact mem_hookShape.2 (by omega)

/-- A hook determines both of its arms. -/
theorem hookShape_inj {a b a' b' : ℕ} : hookShape a b = hookShape a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h => ?_, fun h => by rw [h.1, h.2]⟩
  have h1 := congrArg (fun μ : YoungDiagram => μ.rowLen 0) h
  have h2 := congrArg (fun μ : YoungDiagram => μ.colLen 0) h
  simp only [rowLen_zero_hookShape, colLen_zero_hookShape] at h1 h2
  omega

/-- A hook is not empty. -/
theorem hookShape_ne_bot (a b : ℕ) : hookShape a b ≠ ⊥ := fun h => by
  have := card_hookShape a b
  rw [h, card_bot] at this
  omega

/-- The hook without arms is the single box. -/
theorem hookShape_zero_zero : hookShape 0 0 = ofRowLens [1] (by decide) :=
  YoungDiagram.ext (by decide)

end YoungDiagram

namespace TubaWenzl

open YoungDiagram

/-- Lengthening the row of a hook by one box gives an adjacent diagram. -/
theorem adjacent_hookShape_right (a b : ℕ) : Adjacent (hookShape a b) (hookShape (a + 1) b) :=
  Or.inl ⟨hookShape_le_hookShape (by omega) le_rfl, by simp only [card_hookShape]; omega⟩

/-- Lengthening the column of a hook by one box gives an adjacent diagram. -/
theorem adjacent_hookShape_below (a b : ℕ) : Adjacent (hookShape a b) (hookShape a (b + 1)) :=
  Or.inl ⟨hookShape_le_hookShape le_rfl (by omega), by simp only [card_hookShape]; omega⟩

/-- The diagrams one box away from a hook: hooks, the empty diagram below the one-box diagram,
and a diagram with the cell `(1, 1)`. -/
theorem adjacent_hookShape_cases {a b : ℕ} {ν : YoungDiagram}
    (h : Adjacent (hookShape a b) ν) :
    ν = hookShape (a + 1) b ∨ ν = hookShape a (b + 1) ∨
      (1 ≤ a ∧ ν = hookShape (a - 1) b) ∨ (1 ≤ b ∧ ν = hookShape a (b - 1)) ∨
      (ν = ⊥ ∧ a = 0 ∧ b = 0) ∨
      (1 ≤ a ∧ 1 ≤ b ∧ hookShape a b ≤ ν ∧ (1, 1) ∈ ν) := by
  rcases h with ⟨hle, hc⟩ | ⟨hle, hc⟩
  · obtain ⟨⟨i, j⟩, hn, hins, h1, h2⟩ := exists_cell_of_le_of_card hle hc
    simp only [mem_hookShape] at hn h1 h2
    rcases (show (i = 0 ∧ j = a + 1) ∨ (i = b + 1 ∧ j = 0) ∨
        (i = 1 ∧ j = 1 ∧ 1 ≤ a ∧ 1 ≤ b) by omega) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, ha, hb⟩
    · refine Or.inl (YoungDiagram.ext (Finset.ext fun ⟨x, y⟩ => ?_))
      rw [hins, Finset.mem_insert, mem_cells, mem_cells, mem_hookShape, mem_hookShape,
        Prod.mk.injEq]
      omega
    · refine Or.inr (Or.inl (YoungDiagram.ext (Finset.ext fun ⟨x, y⟩ => ?_)))
      rw [hins, Finset.mem_insert, mem_cells, mem_cells, mem_hookShape, mem_hookShape,
        Prod.mk.injEq]
      omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hb, hle, ?_⟩))))
      rw [← mem_cells, hins]
      exact Finset.mem_insert_self _ _
  · obtain ⟨⟨i, j⟩, hn, hins, -, -⟩ := exists_cell_of_le_of_card hle hc
    have hν : ∀ x y, (x, y) ∈ ν ↔ (x, y) ∈ hookShape a b ∧ ¬(x = i ∧ y = j) := fun x y => by
      rw [← mem_cells, ← mem_cells, hins, Finset.mem_insert, Prod.mk.injEq]
      constructor
      · exact fun h => ⟨Or.inr h, fun e => hn (by rw [← mem_cells]; rwa [e.1, e.2] at h)⟩
      · exact fun h => h.1.resolve_left h.2
    have hij : (i, j) ∈ hookShape a b := by
      rw [← mem_cells, hins]
      exact Finset.mem_insert_self _ _
    have hmax : ∀ x y, i ≤ x → j ≤ y → (x, y) ∈ hookShape a b → x = i ∧ y = j :=
      fun x y hx hy hxy => by_contra fun e => hn (ν.up_left_mem hx hy ((hν x y).2 ⟨hxy, e⟩))
    rw [mem_hookShape] at hij
    have hcases : (i = 0 ∧ j = a) ∨ (i = b ∧ j = 0) := by
      rcases hij with ⟨hi, hj⟩ | ⟨hj, hi⟩
      · have := hmax 0 a hi.le hj (mem_hookShape.2 (Or.inl ⟨rfl, le_rfl⟩))
        omega
      · have := hmax b 0 hi hj.le (mem_hookShape.2 (Or.inr ⟨rfl, le_rfl⟩))
        omega
    have hcorner : i = 0 → j = 0 → a = 0 ∧ b = 0 := fun hi hj => by
      have := hmax 0 a hi.le (hj.le.trans (Nat.zero_le a)) (mem_hookShape.2 (Or.inl ⟨rfl, le_rfl⟩))
      have := hmax b 0 (hi.le.trans (Nat.zero_le b)) hj.le (mem_hookShape.2 (Or.inr ⟨rfl, le_rfl⟩))
      omega
    rcases (show (i = 0 ∧ j = a ∧ 1 ≤ a) ∨ (i = b ∧ j = 0 ∧ 1 ≤ b) ∨
        (i = 0 ∧ j = 0 ∧ a = 0 ∧ b = 0) by
          by_cases h0 : i = 0 ∧ j = 0
          · have := hcorner h0.1 h0.2
            omega
          · omega) with
      ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, ha, hb'⟩
    · refine Or.inr (Or.inr (Or.inl ⟨h1, YoungDiagram.ext (Finset.ext fun ⟨x, y⟩ => ?_)⟩))
      rw [mem_cells, mem_cells, hν, mem_hookShape, mem_hookShape]
      omega
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨h1,
        YoungDiagram.ext (Finset.ext fun ⟨x, y⟩ => ?_)⟩)))
      rw [mem_cells, mem_cells, hν, mem_hookShape, mem_hookShape]
      omega
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨?_, ha, hb'⟩))))
      refine eq_bot_of_card_eq_zero ?_
      rw [card_hookShape] at hc
      omega

/-- The hooks of an orthogonal label set. -/
theorem hookShape_mem_orthogonalLabels {N M a b : ℕ} :
    hookShape a b ∈ orthogonalLabels N M ↔ b + 1 + min a 1 ≤ N ∧ a + 1 + min b 1 ≤ M := by
  simp only [orthogonalLabels, Set.mem_ofPred_eq, rowLen_zero_hookShape, colLen_zero_hookShape,
    rowLen_one_hookShape, colLen_one_hookShape]

/-- A diagram that contains a hook and the cell `(1, 1)` has a longer sum of two columns. -/
theorem colLen_add_colLen_of_hookShape_le {a b : ℕ} {ν : YoungDiagram}
    (hle : hookShape a b ≤ ν) (h : (1, 1) ∈ ν) : b + 3 ≤ ν.colLen 0 + ν.colLen 1 := by
  have h0 : b < ν.colLen 0 := mem_iff_lt_colLen.1 (hle (mem_hookShape.2 (Or.inr ⟨rfl, le_rfl⟩)))
  have h1 : 1 < ν.colLen 1 := mem_iff_lt_colLen.1 h
  omega

end TubaWenzl
