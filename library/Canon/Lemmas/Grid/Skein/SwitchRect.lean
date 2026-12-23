/-
Lemmas only: rectangles near a point at which two diagonal pairs of cells are switched.
-/
import Canon.Lemmas.Grid.StabilizationBlock
import Canon.Lemmas.Grid.TileSurface.AvoidingComplex

/-!
# Rectangles at a switch of two diagonal pairs of cells

Let the vertical circle `i` follow `i₀` and the horizontal circle `j` follow `j₀`, so that the four
cells at the point `(i, j)` fall into the pair north-west and south-east and the pair south-west
and north-east.  An empty rectangle avoids one pair exactly when it avoids the other, unless one of
its two states passes through the point: one that leaves the point avoids exactly the first pair,
one that arrives there exactly the second.  A rectangle that leaves the point followed by one that
returns covers a full row or column next to the point.
-/

namespace Grid

variable {n : ℕ} {i₀ i j₀ j : Fin n}

/-- The north-west and south-east cells at a point. -/
def crossCells (i₀ i j₀ j : Fin n) : Set (Fin n × Fin n) := {(i₀, j), (i, j₀)}

/-- The south-west and north-east cells at a point. -/
def straightCells (i₀ i j₀ j : Fin n) : Set (Fin n × Fin n) := {(i₀, j₀), (i, j)}

/-- An arc with no end at `i` meets `i` and the circle before it together. -/
theorem inArc_pred_iff (hi : (i : ℕ) = i₀ + 1) {a b : Fin n} (ha : a ≠ i) (hb : b ≠ i) :
    InArc a b i₀ ↔ InArc a b i := by
  simp only [ne_eq, Fin.ext_iff] at ha hb
  simp only [InArc, Fin.le_def, Fin.lt_def]
  omega

/-- An arc starting at `i` meets `i` and not the circle before it. -/
theorem inArc_start (hi : (i : ℕ) = i₀ + 1) {b : Fin n} (hb : b ≠ i) :
    InArc i b i ∧ ¬ InArc i b i₀ := by
  simp only [ne_eq, Fin.ext_iff] at hb
  simp only [InArc, Fin.le_def, Fin.lt_def]
  omega

/-- An arc ending at `i` meets the circle before it and not `i`. -/
theorem inArc_end (hi : (i : ℕ) = i₀ + 1) {a : Fin n} (ha : a ≠ i) :
    InArc a i i₀ ∧ ¬ InArc a i i := by
  simp only [ne_eq, Fin.ext_iff] at ha
  simp only [InArc, Fin.le_def, Fin.lt_def]
  omega

/-- Two opposite arcs cover the circle. -/
theorem inArc_or_inArc {a b : Fin n} (hab : a ≠ b) (x : Fin n) : InArc a b x ∨ InArc b a x := by
  simp only [ne_eq, Fin.ext_iff] at hab
  simp only [InArc, Fin.le_def, Fin.lt_def]
  omega

/-- Avoiding the first diagonal pair. -/
theorem RectB.avoids_crossCells (r : RectB n) :
    r.Avoids (crossCells i₀ i j₀ j) ↔
      ¬ (InArc r.left r.right i₀ ∧ InArc r.bottom r.top j) ∧
        ¬ (InArc r.left r.right i ∧ InArc r.bottom r.top j₀) := by
  simp only [RectB.Avoids, crossCells, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
    forall_eq, RectB.chain_eq_zero_iff]

/-- Avoiding the second diagonal pair. -/
theorem RectB.avoids_straightCells (r : RectB n) :
    r.Avoids (straightCells i₀ i j₀ j) ↔
      ¬ (InArc r.left r.right i₀ ∧ InArc r.bottom r.top j₀) ∧
        ¬ (InArc r.left r.right i ∧ InArc r.bottom r.top j) := by
  simp only [RectB.Avoids, straightCells, Set.mem_insert_iff, Set.mem_singleton_iff,
    forall_eq_or_imp, forall_eq, RectB.chain_eq_zero_iff]

namespace EmptyRectB

variable (r : EmptyRectB n)

/-- A rectangle that moves the point on a circle has a side on it. -/
theorem left_eq_or_right_eq {x : Fin n} (h : r.src x ≠ r.tgt x) :
    r.rect.left = x ∨ r.rect.right = x := by
  by_contra h'
  push Not at h'
  exact h (r.agree x (Ne.symm h'.1) (Ne.symm h'.2)).symm

/-- A rectangle leaving the point avoids exactly the first pair. -/
theorem avoids_cross_of_leaves (hi : (i : ℕ) = i₀ + 1) (hj : (j : ℕ) = j₀ + 1)
    (hs : r.src i = j) (ht : r.tgt i ≠ j) :
    r.rect.Avoids (crossCells i₀ i j₀ j) ∧ ¬ r.rect.Avoids (straightCells i₀ i j₀ j) := by
  rw [RectB.avoids_crossCells, RectB.avoids_straightCells]
  rcases r.left_eq_or_right_eq (x := i) (hs ▸ Ne.symm ht) with h | h <;> subst h
  · have hb : r.rect.bottom = j := r.src_left ▸ hs
    have h1 := inArc_start hi (b := r.rect.right) r.rect.left_ne_right.symm
    have h2 := inArc_start hj (b := r.rect.top) (hb ▸ r.rect.bottom_ne_top.symm)
    subst hb
    tauto
  · have ht' : r.rect.top = j := r.src_right ▸ hs
    have h1 := inArc_end hi (a := r.rect.left) r.rect.left_ne_right
    have h2 := inArc_end hj (a := r.rect.bottom) (ht' ▸ r.rect.bottom_ne_top)
    subst ht'
    tauto

/-- A rectangle arriving at the point avoids exactly the second pair. -/
theorem avoids_straight_of_arrives (hi : (i : ℕ) = i₀ + 1) (hj : (j : ℕ) = j₀ + 1)
    (hs : r.src i ≠ j) (ht : r.tgt i = j) :
    r.rect.Avoids (straightCells i₀ i j₀ j) ∧ ¬ r.rect.Avoids (crossCells i₀ i j₀ j) := by
  rw [RectB.avoids_crossCells, RectB.avoids_straightCells]
  rcases r.left_eq_or_right_eq (x := i) (ht ▸ hs) with h | h <;> subst h
  · have ht' : r.rect.top = j := r.tgt_left ▸ ht
    have h1 := inArc_start hi (b := r.rect.right) r.rect.left_ne_right.symm
    have h2 := inArc_end hj (a := r.rect.bottom) (ht' ▸ r.rect.bottom_ne_top)
    subst ht'
    tauto
  · have hb : r.rect.bottom = j := r.tgt_right ▸ ht
    have h1 := inArc_end hi (a := r.rect.left) r.rect.left_ne_right
    have h2 := inArc_start hj (b := r.rect.top) (hb ▸ r.rect.bottom_ne_top.symm)
    subst hb
    tauto

/-- A rectangle whose states agree about the point avoids the two pairs together. -/
theorem avoids_cross_iff_straight (hi : (i : ℕ) = i₀ + 1) (hj : (j : ℕ) = j₀ + 1)
    (h : r.src i = j ↔ r.tgt i = j) :
    r.rect.Avoids (crossCells i₀ i j₀ j) ↔ r.rect.Avoids (straightCells i₀ i j₀ j) := by
  rw [RectB.avoids_crossCells, RectB.avoids_straightCells]
  by_cases hc : r.rect.left ≠ i ∧ r.rect.right ≠ i
  · rw [inArc_pred_iff hi hc.1 hc.2]
    tauto
  · have hr : r.rect.bottom ≠ j ∧ r.rect.top ≠ j := by
      rw [not_and_or, not_not, not_not] at hc
      have hne := r.rect.bottom_ne_top
      rcases hc with hc | hc <;> subst hc
      · rw [r.src_left, r.tgt_left] at h
        exact ⟨fun hh => hne (hh.trans (h.1 hh).symm), fun hh => hne ((h.2 hh).trans hh.symm)⟩
      · rw [r.src_right, r.tgt_right] at h
        exact ⟨fun hh => hne (hh.trans (h.2 hh).symm), fun hh => hne ((h.1 hh).trans hh.symm)⟩
    rw [inArc_pred_iff hj hr.1 hr.2]

/-- A rectangle leaving the point, followed by one returning to it, covers a full row or column
next to the point; so they do not both avoid a set meeting these four lines. -/
theorem not_avoids_of_leaves_returns (r' : EmptyRectB n) (hi : (i : ℕ) = i₀ + 1)
    (hj : (j : ℕ) = j₀ + 1) {Q : Set (Fin n × Fin n)}
    (hcol₀ : ∃ y, (i₀, y) ∈ Q) (hcol : ∃ y, (i, y) ∈ Q)
    (hrow₀ : ∃ x, (x, j₀) ∈ Q) (hrow : ∃ x, (x, j) ∈ Q)
    (hrr' : r.tgt = r'.src) (hs : r.src i = j) (hm : r.tgt i ≠ j) (ht : r'.tgt i = j) :
    ¬ (r.rect.Avoids Q ∧ r'.rect.Avoids Q) := by
  rintro ⟨hQ, hQ'⟩
  have key : ∀ p ∈ Q, ¬ ((InArc r.rect.left r.rect.right p.1 ∧
      InArc r.rect.bottom r.rect.top p.2) ∨
      (InArc r'.rect.left r'.rect.right p.1 ∧ InArc r'.rect.bottom r'.rect.top p.2)) :=
    fun p hp hh => hh.elim ((r.rect.chain_eq_zero_iff p.1 p.2).1 (hQ p hp))
      ((r'.rect.chain_eq_zero_iff p.1 p.2).1 (hQ' p hp))
  rcases r.left_eq_or_right_eq (x := i) (hs ▸ Ne.symm hm) with h | h <;>
    rcases r'.left_eq_or_right_eq (x := i) (by rw [← hrr', ht]; exact hm) with h' | h'
  · obtain ⟨y, hy⟩ := hcol
    have e1 : r.rect.bottom = j := by rw [← r.src_left, h, hs]
    have e2 : r'.rect.top = j := by rw [← r'.tgt_left, h', ht]
    have e3 : r'.rect.bottom = r.rect.top := by rw [← r'.src_left, h', ← hrr', ← h, r.tgt_left]
    refine key _ hy
      ((inArc_or_inArc r.rect.bottom_ne_top y).imp (fun hh => ⟨?_, hh⟩) fun hh => ⟨?_, ?_⟩)
    · rw [h]; exact (inArc_start hi (h ▸ r.rect.left_ne_right.symm)).1
    · rw [h']; exact (inArc_start hi (h' ▸ r'.rect.left_ne_right.symm)).1
    · rw [e2, e3, ← e1]; exact hh
  · obtain ⟨x, hx⟩ := hrow
    have e1 : r.rect.bottom = j := by rw [← r.src_left, h, hs]
    have e2 : r'.rect.bottom = j := by rw [← r'.tgt_right, h', ht]
    have e3 : r'.rect.left = r.rect.right := r.tgt.injective (by
      rw [r.tgt_right, e1, hrr', r'.src_left, e2])
    refine key _ hx
      ((inArc_or_inArc r.rect.left_ne_right x).imp (fun hh => ⟨hh, ?_⟩) fun hh => ⟨?_, ?_⟩)
    · rw [e1]; exact (inArc_start hj (e1 ▸ r.rect.bottom_ne_top.symm)).1
    · rw [h', e3, ← h]; exact hh
    · rw [e2]; exact (inArc_start hj (e2 ▸ r'.rect.bottom_ne_top.symm)).1
  · obtain ⟨x, hx⟩ := hrow₀
    have e1 : r.rect.top = j := by rw [← r.src_right, h, hs]
    have e2 : r'.rect.top = j := by rw [← r'.tgt_left, h', ht]
    have e3 : r'.rect.right = r.rect.left := r.tgt.injective (by
      rw [r.tgt_left, e1, hrr', r'.src_right, e2])
    refine key _ hx
      ((inArc_or_inArc r.rect.left_ne_right x).imp (fun hh => ⟨hh, ?_⟩) fun hh => ⟨?_, ?_⟩)
    · rw [e1]; exact (inArc_end hj (e1 ▸ r.rect.bottom_ne_top)).1
    · rw [h', e3, ← h]; exact hh
    · rw [e2]; exact (inArc_end hj (e2 ▸ r'.rect.bottom_ne_top)).1
  · obtain ⟨y, hy⟩ := hcol₀
    have e1 : r.rect.top = j := by rw [← r.src_right, h, hs]
    have e2 : r'.rect.bottom = j := by rw [← r'.tgt_right, h', ht]
    have e3 : r'.rect.top = r.rect.bottom := by rw [← r'.src_right, h', ← hrr', ← h, r.tgt_right]
    refine key _ hy
      ((inArc_or_inArc r.rect.bottom_ne_top y).imp (fun hh => ⟨?_, hh⟩) fun hh => ⟨?_, ?_⟩)
    · rw [h]; exact (inArc_end hi (h ▸ r.rect.left_ne_right)).1
    · rw [h']; exact (inArc_end hi (h' ▸ r'.rect.left_ne_right)).1
    · rw [e2, e3, ← e1]; exact hh

end EmptyRectB

end Grid
