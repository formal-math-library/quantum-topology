/-
Items of surfaces with intervals in place of incoming circles.
-/
import Canon.Lemmas.ChainFactorization.Cellular.OpenLeibniz

/-!
# Intervals in place of incoming circles: items

An incoming circle becomes an interval, and the corners on it, which have no brane, get a brane `b`.
Conversely the corners in a set `N` lose their brane and some intervals become circles.

## Main definitions

* `FurtherNotions.CircleCap.openItem`: an item with intervals in place of incoming circles.
* `FurtherNotions.CircleCap.closeItem`: an item with incoming circles in place of some intervals.

## Main results

* `FurtherNotions.CircleCap.closeItem_openItem`, `FurtherNotions.CircleCap.openItem_closeItem`: the two are
  inverse to each other.
* `FurtherNotions.CircleCap.splitTerms_openItem`: degenerations.
-/

universe u

noncomputable section

namespace FurtherNotions.CircleCap

open ChainFactorization ChainFactorization.CellItem List

variable {L : Type u} {W CI OI OO CI' OI' : Type} (b : L)

/-- A slot with the brane `b` after it if it had none. -/
def fillCorner (x : ℕ × Option L) : ℕ × Option L := (x.1, some (x.2.getD b))

/-- An item with the brane `b` on the incoming circles, which become intervals. -/
def openItem (e : CI ⊕ OI → OI') : CellItem L W CI OI OO → CellItem L W CI' OI' OO
  | freeDisc l => freeDisc l
  | disc w => disc (w.map (fillCorner b))
  | annulus c w => annulus c (w.map (fillCorner b))
  | edge p q => edge p q
  | closedIn c a => openIn (e (.inl c)) a
  | openIn o a => openIn (e (.inr o)) a
  | openOut o a => openOut o a

section Open

variable (e : CI ⊕ OI → OI') (x : CellItem L W CI OI OO)

/-- The slots with their branes. -/
theorem word_openItem :
    (openItem b e x : CellItem L W CI' OI' OO).word = x.word.map (fillCorner b) := by
  cases x <;> rfl

/-- Edges and boundaries sit at the same slots. -/
theorem ends_openItem : (openItem b e x : CellItem L W CI' OI' OO).ends = x.ends := by
  cases x <;> rfl

/-- The degree does not change. -/
theorem degree_openItem (d : ℤ) :
    (openItem b e x : CellItem L W CI' OI' OO).degree d = x.degree d := by
  cases x <;> simp [openItem, degree, cellDim, detCount]

/-- Slots may be renamed before or after. -/
theorem openItem_mapSlots (g : ℕ → ℕ) :
    (openItem b e (x.mapSlots g) : CellItem L W CI' OI' OO) = (openItem b e x).mapSlots g := by
  cases x <;> simp [openItem, mapSlots, fillCorner]

/-- Edges and boundaries may be moved before or after. -/
theorem openItem_mapEnds (g : ℕ → ℕ) :
    (openItem b e (x.mapEnds g) : CellItem L W CI' OI' OO) = (openItem b e x).mapEnds g := by
  cases x <;> simp [openItem, mapEnds]

variable {b e x}

/-- Discs come from discs. -/
theorem openItem_eq_disc {w : List (ℕ × Option L)} :
    (openItem b e x : CellItem L W CI' OI' OO) = disc w ↔
      ∃ v, x = disc v ∧ v.map (fillCorner b) = w := by
  cases x <;> simp [openItem]

/-- Annuli come from annuli. -/
theorem openItem_eq_annulus {c : W} {w : List (ℕ × Option L)} :
    (openItem b e x : CellItem L W CI' OI' OO) = annulus c w ↔
      ∃ v, x = annulus c v ∧ v.map (fillCorner b) = w := by
  cases x <;> simp [openItem]

/-- Edges come from edges. -/
theorem openItem_eq_edge {p q : ℕ} :
    (openItem b e x : CellItem L W CI' OI' OO) = edge p q ↔ x = edge p q := by
  cases x <;> simp [openItem]

/-- The first slot of a word. -/
theorem map_fillCorner_eq_cons {w w' : List (ℕ × Option L)} {p : ℕ × Option L} :
    w.map (fillCorner b) = p :: w' ↔
      ∃ v t, w = (p.1, v) :: t ∧ some (v.getD b) = p.2 ∧ t.map (fillCorner b) = w' := by
  rw [map_eq_cons_iff]
  constructor
  · rintro ⟨⟨q, v⟩, t, rfl, rfl, rfl⟩
    exact ⟨v, t, rfl, rfl, rfl⟩
  · rintro ⟨v, t, rfl, h, rfl⟩
    exact ⟨_, t, rfl, Prod.ext rfl h, rfl⟩

variable (b e x)

/-- The last brane of a word. -/
theorem lastBrane_map_fillCorner {w : List (ℕ × Option L)} (hw : w ≠ []) :
    lastBrane (w.map (fillCorner b)) = some ((lastBrane w).getD b) := by
  obtain ⟨w, x, rfl⟩ := w.eq_nil_or_concat.resolve_left hw
  simp [lastBrane, fillCorner]

/-- **Degenerations** of an item with intervals in place of incoming circles. -/
theorem splitTerms_openItem (d : ℤ) : (openItem b e x : CellItem L W CI' OI' OO).splitTerms d =
    (x.splitTerms d).map (Prod.map id (map (openItem b e))) := by
  cases x with
  | disc w =>
    simp only [openItem, splitTerms, CellList.cuts_map, filterMap_map, map_filterMap]
    refine filterMap_congr fun ⟨P, B, R⟩ _ => ?_
    simp only [Function.comp_apply, Prod.map_apply, length_map, ne_eq, map_eq_nil_iff]
    split
    · rename_i h
      have hB : B ≠ [] := by rintro rfl; simp at h
      simp [splitWord, lastBrane_map_fillCorner, h.1, hB, openItem, fillCorner]
    · rfl
  | annulus c w =>
    simp only [openItem, splitTerms, CellList.cuts_map, filterMap_map, map_filterMap, map_append]
    refine congrArg₂ (· ++ ·) (filterMap_congr fun ⟨P, B, R⟩ _ => ?_)
      (filterMap_congr fun ⟨P, B, R⟩ _ => ?_) <;>
      simp only [Function.comp_apply, Prod.map_apply, length_map, ne_eq, map_eq_nil_iff] <;> split
    · rename_i h
      have hB : B ≠ [] := by rintro rfl; simp at h
      simp [splitWord, lastBrane_map_fillCorner, h.1, hB, openItem, fillCorner]
    · rfl
    · rename_i h
      have hP : P ++ B ≠ [] := by simp [h.1]
      have := lastBrane_map_fillCorner b hP
      rw [map_append] at this
      simp [lastBrane_map_fillCorner, this, h.1, openItem, fillCorner]
    · rfl
  | _ => rfl

end Open

open scoped Classical in
/-- A slot without a brane after it if it is in `N`. -/
def clearCorner (N : Set ℕ) (x : ℕ × Option L) : ℕ × Option L :=
  (x.1, if x.1 ∈ N then none else x.2)

variable [IsEmpty CI'] (e : CI ⊕ OI ≃ OI') {N : Set ℕ}

/-- An item without branes in `N` and with circles in place of some incoming intervals. -/
def closeItem (N : Set ℕ) : CellItem L W CI' OI' OO → CellItem L W CI OI OO
  | freeDisc l => freeDisc l
  | disc w => disc (w.map (clearCorner N))
  | annulus c w => annulus c (w.map (clearCorner N))
  | edge p q => edge p q
  | closedIn c _ => isEmptyElim c
  | openIn o a => (e.symm o).elim (closedIn · a) (openIn · a)
  | openOut o a => openOut o a

/-- The slots with their branes. -/
theorem word_closeItem (x : CellItem L W CI' OI' OO) :
    (closeItem e N x).word = x.word.map (clearCorner N) := by
  cases x with
  | closedIn c a => exact isEmptyElim c
  | openIn o a =>
    obtain ⟨k, rfl⟩ := e.surjective o
    cases k <;> simp [closeItem, word]
  | _ => rfl

/-- An item without branes exactly at the slots in `N` is found again. -/
theorem closeItem_openItem {x : CellItem L W CI OI OO} (h : ∀ p ∈ x.word, p.2 = none ↔ p.1 ∈ N) :
    closeItem e N (openItem b e x : CellItem L W CI' OI' OO) = x := by
  have key {w : List (ℕ × Option L)} (h : ∀ p ∈ w, p.2 = none ↔ p.1 ∈ N) :
      (w.map (fillCorner b)).map (clearCorner N) = w := by
    rw [map_map]
    refine (map_congr_left fun p hp => ?_).trans w.map_id
    obtain ⟨a, v⟩ := p
    have := h _ hp
    cases v <;> simp_all [fillCorner, clearCorner]
  cases x with
  | disc w => exact congrArg _ (key h)
  | annulus c w => exact congrArg _ (key h)
  | closedIn c a => simp [openItem, closeItem]
  | openIn o a => simp [openItem, closeItem]
  | _ => rfl

/-- An item with branes everywhere, which are `b` at the slots in `N`, is found again. -/
theorem openItem_closeItem {x : CellItem L W CI' OI' OO}
    (h : ∀ p ∈ x.word, p.2 ≠ none ∧ (p.1 ∈ N → p.2 = some b)) :
    openItem b e (closeItem e N x) = x := by
  have key {w : List (ℕ × Option L)} (h : ∀ p ∈ w, p.2 ≠ none ∧ (p.1 ∈ N → p.2 = some b)) :
      (w.map (clearCorner N)).map (fillCorner b) = w := by
    rw [map_map]
    refine (map_congr_left fun p hp => ?_).trans w.map_id
    obtain ⟨a, v⟩ := p
    obtain ⟨v, rfl⟩ := Option.ne_none_iff_exists'.1 (h _ hp).1
    have := (h _ hp).2
    by_cases ha : a ∈ N <;> simp_all [fillCorner, clearCorner]
  cases x with
  | disc w => exact congrArg _ (key h)
  | annulus c w => exact congrArg _ (key h)
  | closedIn c a => exact isEmptyElim c
  | openIn o a =>
    obtain ⟨k, rfl⟩ := e.surjective o
    cases k <;> simp [openItem, closeItem]
  | _ => rfl

end FurtherNotions.CircleCap

end
