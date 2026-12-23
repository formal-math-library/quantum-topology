/-
The gradings of the states of the extreme slice on the circles outside the axis.
-/
import Canon.Lemmas.Dowlin.DesignedGrid.Word
import Canon.Lemmas.Grid.BraidWordCount
import Canon.Lemmas.Grid.StateSumDet
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisSlice

/-!
# The Alexander grading on the outer states

The lines of the grid with the axis meet the rows of the designed grid as the lines of that grid
do, and the two rows of the axis each on one side of its rectangle.  On the states of the slice
with a given inner part the total Alexander grading is therefore minus the sum of the positions
of the outer points in the designed grid, up to a constant: half of the number of components, of
a number independent of the word, and of the positions of the strands that jump in the columns
from `n` on (`Grid.BraidGrid.exists_two_mul_totalAlexander_lift`).

## Main declarations

* `Grid.BraidGrid.card_filter_rowsBefore_axis`, `Grid.BraidGrid.card_cut_below`.
* `Grid.BraidGrid.outerLine`, `Grid.BraidGrid.exists_two_mul_totalAlexander_lift`.
-/

open Finset Equiv

namespace Grid

/-- The exponent of the state sum from the positions of the jumping strands. -/
theorem Diagram.stateSumExponent_eq {N : ℕ} (G : Diagram N) :
    G.stateSumExponent = (Fintype.card G.Component : ℤ) - G.braidStrands +
      ∑ i : Fin N, ((G.rankBefore i (G.X i) : ℤ) + G.rankBefore (i + 1) (G.O i)) := by
  have h := G.pairCount_sub_pairCount_add_rankBefore
  unfold Diagram.stateSumExponent
  rw [sum_add_distrib]
  linarith

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hnm : n ≤ m) (e : Bool)

/-- A line of the grid with the axis has the same old columns on its left as the line `c`. -/
def IsLineShift (n c c' : ℕ) : Prop :=
  ∀ j : Fin (size w), (axisCol w (n := n) j : ℕ) < c' ↔ (j : ℕ) < c

/-- The line before the first column. -/
theorem isLineShift_zero : IsLineShift w n 0 0 := fun j => by simp

/-- The lines up to that of the second column of the axis. -/
theorem isLineShift_succ {c : ℕ} (hc : c ≤ n) : IsLineShift w n c (c + 1) := fun j => by
  simp only [axisCol]
  split_ifs <;> omega

/-- The lines from the second column of the axis on. -/
theorem isLineShift_add_two {c : ℕ} (hc : n ≤ c) : IsLineShift w n c (c + 2) := fun j => by
  simp only [axisCol]
  split_ifs <;> omega

/-- The row of the axis `b` is met by the line `c'`. -/
abbrev SideMet (n c' : ℕ) (e b : Bool) : Prop :=
  if b = e then c' = 0 ∨ n + 1 < c' else 1 ≤ c' ∧ c' ≤ n + 1

/-- An old row is met exactly if it is met in the designed grid. -/
theorem axisRow_mem_rowsBefore {c c' : ℕ} (h : IsLineShift w n c c') (i : Fin (size w)) :
    axisRow w (n := n) i ∈ (axisDiagram w hnm (crossings w) e).rowsBefore c' ↔
      i ∈ (diagram w (crossings w)).rowsBefore c := by
  set G := diagram w (crossings w)
  have hO : (axisDiagram w hnm (crossings w) e).O.symm (axisRow w (n := n) i) =
      axisCol w (n := n) (G.O.symm i) := by
    rw [symm_apply_eq, axisDiagram_O, apply_symm_apply]
  have hX : (axisDiagram w hnm (crossings w) e).X.symm (axisRow w (n := n) i) =
      axisCol w (n := n) (G.X.symm i) := by
    rw [symm_apply_eq, axisDiagram_X, apply_symm_apply]
  have hmono : (axisCol w (n := n) (G.X.symm i) : ℕ) < axisCol w (n := n) (G.O.symm i) ↔
      (G.X.symm i : ℕ) < G.O.symm i := by
    simp only [axisCol]
    split_ifs <;> omega
  rw [Diagram.mem_rowsBefore, Diagram.mem_rowsBefore, hO, hX, hmono, h]
  simp only [← not_lt, h _]

/-- A row of the axis is met on one side of its rectangle. -/
theorem axisSideRow_mem_rowsBefore (b : Bool) (c' : ℕ) :
    axisSideRow w (n := n) b ∈ (axisDiagram w hnm (crossings w) e).rowsBefore c' ↔
      SideMet n c' e b := by
  have hO : (axisDiagram w hnm (crossings w) e).O.symm (axisSideRow w (n := n) b) =
      axisSideCol w hnm (!e ^^ b) := by
    rw [symm_apply_eq, axisDiagram_O_side]
    cases e <;> cases b <;> rfl
  have hX : (axisDiagram w hnm (crossings w) e).X.symm (axisSideRow w (n := n) b) =
      axisSideCol w hnm (e ^^ b) := by
    rw [symm_apply_eq, axisDiagram_X_side]
    cases e <;> cases b <;> rfl
  rw [Diagram.mem_rowsBefore, hO, hX, SideMet]
  cases e <;> cases b <;>
    simp only [axisSideCol, Bool.not_false, Bool.not_true, Bool.bne_true, Bool.bne_false,
      Bool.false_eq_true, Bool.true_eq_false, if_true, if_false] <;>
    omega

/-- Rows met by a line of the grid with the axis, by those of the designed grid and of the axis. -/
theorem card_filter_rowsBefore_axis {c c' : ℕ} (h : IsLineShift w n c c')
    (p : Fin (size w + 2) → Prop) [DecidablePred p] :
    (((axisDiagram w hnm (crossings w) e).rowsBefore c').filter p).card =
      (((diagram w (crossings w)).rowsBefore c).filter fun i => p (axisRow w (n := n) i)).card +
        (univ.filter fun b => SideMet n c' e b ∧ p (axisSideRow w (n := n) b)).card := by
  have key : ∀ (s : Finset (Fin (size w + 2))), (s.filter p).card =
      (univ.filter fun x : Fin (size w) ⊕ Bool =>
        (axisRowEquiv w (n := n)) x ∈ s ∧ p (axisRowEquiv w (n := n) x)).card := fun s => by
    rw [← card_map (axisRowEquiv w (n := n)).toEmbedding]
    congr 1
    ext y
    simp only [mem_filter, mem_map, mem_univ, true_and, Equiv.coe_toEmbedding]
    exact ⟨fun hy => ⟨(axisRowEquiv w (n := n)).symm y, by simpa using hy, by simp⟩,
      by rintro ⟨x, hx, rfl⟩; exact hx⟩
  rw [key, ← univ_disjSum_univ,
    show ∀ q : Fin (size w) ⊕ Bool → Prop, ∀ [DecidablePred q],
      ((univ.disjSum univ).filter q) = (univ.filter fun i => q (.inl i)).disjSum
        (univ.filter fun b => q (.inr b)) from fun q _ => by ext (x | x) <;> simp,
    card_disjSum]
  congr 1
  · congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    rw [← axisRow_mem_rowsBefore w hnm e h i]
    rfl
  · congr 1
    ext b
    simp only [mem_filter, mem_univ, true_and]
    rw [← axisSideRow_mem_rowsBefore w hnm e b c']
    rfl

/-- The position of a point in the grid with the axis. -/
theorem rankBefore_axis {c c' : ℕ} (h : IsLineShift w n c c') (ρ : Fin (size w + 2)) :
    (axisDiagram w hnm (crossings w) e).rankBefore c' ρ =
      (((diagram w (crossings w)).rowsBefore c).filter fun i : Fin (size w) =>
        (i : ℕ) < if (ρ : ℕ) ≤ size w - n then (ρ : ℕ) else ρ - 1).card +
        (univ.filter fun b => SideMet n c' e b ∧ axisSideRow w (n := n) b < ρ).card := by
  unfold Diagram.rankBefore
  rw [card_filter_rowsBefore_axis w hnm e h fun j => j < ρ]
  congr 2
  refine filter_congr fun i _ => ?_
  simp only [Fin.lt_def, axisRow]
  split_ifs <;> omega

/-- A row met on the lines before the left ends from `0` to `m`. -/
theorem mem_rowsBefore_left {i : ℕ} (hi : i ≤ m) (x : Row w) :
    rowIdx w x ∈ (diagram w (crossings w)).rowsBefore i ↔
      (∃ k : Fin m, i ≤ (k : ℕ) ∧ x = .top k) ∨
        ∃ k : Fin m, (k : ℕ) < i ∧ x = .strand k 0 := by
  set G := diagram w (crossings w)
  have hlt : ∀ j, ∀ hj : j < m, ∀ y, rowIdx w y ∈ G.rowsBefore j ↔
      (∃ k : Fin m, j ≤ (k : ℕ) ∧ y = .top k) ∨
        ∃ k : Fin m, (k : ℕ) < j ∧ y = .strand k 0 := fun j hj y => by
    have h := rowsBefore_colIdx w (.left ⟨j, hj⟩)
    rw [colIdx_left_val] at h
    simp only [G, h, mem_map_equiv, mem_filter, mem_univ, true_and, alive_left_iff, Fin.le_def,
      Fin.lt_def]
    simp
  rcases Nat.lt_or_eq_of_le hi with hi | rfl
  · exact hlt i hi x
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · have he : IsEmpty (Fin (size w)) := by
        refine ⟨fun a => ?_⟩
        rcases (colIdx w).symm a with k | ⟨t, k⟩ | ⟨t, b⟩ | k
        · exact k.elim0
        · exact k.elim0
        · exact (lo w t).elim0
        · exact k.elim0
      exact he.elim (rowIdx w x)
    · let k₀ : Fin i := ⟨i - 1, by omega⟩
      have h := G.rowsBefore_succ (colIdx w (.left k₀))
      have hk : ((colIdx w (.left k₀) : Fin (size w)) : ℕ) = i - 1 := colIdx_left_val w k₀
      rw [hk, Nat.sub_add_cancel hpos] at h
      simp only [h, mem_insert, mem_erase, hlt (i - 1) (by omega), G, diagram_O, diagram_X,
        ne_eq, EmbeddingLike.apply_eq_iff_eq, rowO, rowX]
      constructor
      · rintro (rfl | ⟨hne, ⟨k, hk', rfl⟩ | ⟨k, hk', rfl⟩⟩)
        · exact Or.inr ⟨k₀, k₀.isLt, rfl⟩
        · exact absurd (congrArg Row.top (Fin.ext (by simp [k₀]; omega) : k = k₀)) hne
        · exact Or.inr ⟨k, k.isLt, rfl⟩
      · rintro (⟨k, hk', rfl⟩ | ⟨k, -, rfl⟩)
        · exact absurd k.isLt (not_lt.2 hk')
        · by_cases hk' : k = k₀
          · exact Or.inl (by rw [hk'])
          · refine Or.inr ⟨by simp, Or.inr ⟨k, ?_, rfl⟩⟩
            have : (k : ℕ) ≠ i - 1 := fun e => hk' (Fin.ext e)
            omega

/-- The rows met before a left end below the closing arc of a position. -/
theorem card_cut_below {i p : ℕ} (hi : i ≤ m) (hp : p ≤ m) :
    (((diagram w (crossings w)).rowsBefore i).filter fun r : Fin (size w) =>
      (r : ℕ) < size w - p).card = i + (m - max i p) := by
  classical
  let f : Fin m → Fin (size w) := fun k =>
    rowIdx w (if (k : ℕ) < i then .strand k 0 else .top k)
  have hf : Function.Injective f := fun a b hab => by
    have := (rowIdx w).injective hab
    split_ifs at this <;> simp at this <;> exact this
  have hlow : ∀ k : Fin m, (rowIdx w (.strand k 0) : ℕ) < size w - m := fun k =>
    not_le.1 fun h => by
    obtain ⟨k', -, hk'⟩ := (rowIdx_ge_iff w le_rfl _).1 h
    exact nomatch hk'
  have hset : ((diagram w (crossings w)).rowsBefore i).filter
      (fun r : Fin (size w) => (r : ℕ) < size w - p) =
        (univ.filter fun k : Fin m => (k : ℕ) < i ∨ max i p ≤ (k : ℕ)).image f := by
    ext r
    obtain ⟨x, rfl⟩ := (rowIdx w).surjective r
    have hms := le_size w
    simp only [mem_filter, mem_rowsBefore_left w hi, mem_image, mem_univ, true_and, f]
    constructor
    · rintro ⟨⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩, hlt⟩
      · rw [rowIdx_top_val] at hlt
        exact ⟨k, Or.inr (by omega), by rw [if_neg (not_lt.2 hk)]⟩
      · exact ⟨k, Or.inl hk, by rw [if_pos hk]⟩
    · rintro ⟨k, hk, hx⟩
      have hk' := k.isLt
      obtain rfl := ((rowIdx w).injective hx).symm
      split_ifs with h
      · exact ⟨Or.inr ⟨k, h, rfl⟩, lt_of_lt_of_le (hlow k) (by omega)⟩
      · refine ⟨Or.inl ⟨k, not_lt.1 h, rfl⟩, ?_⟩
        rw [rowIdx_top_val]
        omega
  rw [hset, card_image_of_injective _ hf, ← card_map Fin.valEmbedding]
  have h2 : (univ.filter fun k : Fin m => (k : ℕ) < i ∨ max i p ≤ (k : ℕ)).map Fin.valEmbedding =
      range i ∪ Ico (max i p) m := by
    ext a
    simp only [mem_map, mem_filter, mem_univ, true_and, mem_union, mem_range, mem_Ico,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨k, hk | hk, rfl⟩
      · exact Or.inl hk
      · exact Or.inr ⟨hk, k.isLt⟩
    · rintro (ha | ha)
      · exact ⟨⟨a, by omega⟩, Or.inl ha, rfl⟩
      · exact ⟨⟨a, ha.2⟩, Or.inr ha.1, rfl⟩
  rw [h2, card_union_of_disjoint, card_range, Nat.card_Ico]
  rw [disjoint_left]
  intro a ha hb
  rw [mem_range] at ha
  rw [mem_Ico] at hb
  omega

/-- The position of the strand that arrives at a left end. -/
theorem rankBefore_left_O (k : Fin m) :
    (diagram w (crossings w)).rankBefore ((k : ℕ) + 1) (rowIdx w (.strand k 0)) = k := by
  have hset : ((diagram w (crossings w)).rowsBefore ((k : ℕ) + 1)).filter
      (fun r => r < rowIdx w (.strand k 0)) =
        (Iio k).image fun j => rowIdx w (.strand j 0) := by
    ext r
    obtain ⟨x, rfl⟩ := (rowIdx w).surjective r
    simp only [mem_filter, mem_rowsBefore_left w (k.isLt), (rowIdx w).lt_iff_lt, mem_image, mem_Iio,
      EmbeddingLike.apply_eq_iff_eq]
    constructor
    · rintro ⟨⟨j, -, rfl⟩ | ⟨j, -, rfl⟩, hlt⟩
      · rw [row_lt w (rowKey_top w j) (rowKey_strand w k 0)] at hlt
        have := k.isLt
        omega
      · rw [row_lt w (rowKey_strand w j 0) (rowKey_strand w k 0)] at hlt
        exact ⟨j, Fin.lt_def.2 (by simp only [Fin.val_zero] at hlt; omega), rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rw [Fin.lt_def] at hj
      refine ⟨Or.inr ⟨j, by omega, rfl⟩, ?_⟩
      rw [row_lt w (rowKey_strand w j 0) (rowKey_strand w k 0)]
      omega
  unfold Diagram.rankBefore
  rw [hset, card_image_of_injective _ fun a b h => (Row.strand.inj ((rowIdx w).injective h)).1,
    Fin.card_Iio]

/-- The line of the designed grid at an outer circle. -/
def outerLine (n i : ℕ) : ℕ := if i = 0 then 0 else i + n - 1

/-- The positions of the strands that jump in the columns from `n` on, before and after. -/
def windowSum (n : ℕ) : ℤ :=
  ∑ j : Fin (size w), if n ≤ (j : ℕ) then
    ((diagram w (crossings w)).rankBefore j ((diagram w (crossings w)).X j) : ℤ) +
      (diagram w (crossings w)).rankBefore ((j : ℕ) + 1) ((diagram w (crossings w)).O j) else 0

/-- **The Alexander grading on the outer states**: see the module docstring. -/
theorem exists_two_mul_totalAlexander_lift (hn : 0 < n) (x₀ : Perm (Fin (n + 1))) :
    ∃ K : ℤ, ∀ (w : List (Fin (m - 1) × Bool)) (v : Perm (Fin (size w - n + 1))),
      2 * (axisDiagram w hnm (crossings w) e).totalAlexander ((axisSplit w hnm).lift x₀ v) =
        Fintype.card (axisDiagram w hnm (crossings w) e).Component + K + windowSum w n -
          2 * ∑ i : Fin (size w - n + 1), ((diagram w (crossings w)).rankBefore
            (outerLine n i) ⟨(v i : ℕ), by have := le_size w; omega⟩ : ℤ) := by
  refine ⟨-((m : ℤ) + 1) + ∑ j : Fin n, (((m - 1 + if e then 1 else 0 : ℕ) : ℤ) + ((j : ℕ) : ℤ)) +
      (4 * (m : ℤ) - n) + (if e then 0 else (n : ℤ)) -
      2 * ∑ i : Fin (n + 1),
        (((i : ℕ) + (m - max (i : ℕ) (n - (x₀ i : ℕ))) + if e then 1 else 0 : ℕ) : ℤ),
    fun w v => ?_⟩
  set D := axisDiagram w hnm (crossings w) e with hD
  set G := diagram w (crossings w) with hG
  have hms := le_size w
  have hside : ∀ b, ∀ c' : ℕ, ∀ ρ : Fin (size w + 2),
      (b = false → (size w - n < (ρ : ℕ)) ∧ (ρ : ℕ) ≤ size w + 1) →
      b = false → (univ.filter fun b' => SideMet n c' e b' ∧
        axisSideRow w (n := n) b' < ρ).card = if SideMet n c' e false then 1 else 0 := by
    rintro _ c' ρ hρ rfl
    obtain ⟨h1, h2⟩ := hρ rfl
    split_ifs with hmet
    · refine card_eq_one.2 ⟨false, ?_⟩
      ext b'
      cases b' <;> simp [hmet, Fin.lt_def, axisSideRow]
      · omega
      · omega
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun b' _ hb' => ?_)
      cases b'
      · exact hmet hb'.1
      · have := hb'.2
        simp [Fin.lt_def, axisSideRow] at this
        omega
  have hnone : ∀ c' : ℕ, ∀ ρ : Fin (size w + 2), (ρ : ℕ) ≤ size w - n →
      (univ.filter fun b' => SideMet n c' e b' ∧ axisSideRow w (n := n) b' < ρ).card = 0 :=
    fun c' ρ hρ => card_eq_zero.2 (filter_eq_empty_iff.2 fun b' _ hb' => by
      have := hb'.2
      cases b' <;> simp [Fin.lt_def, axisSideRow] at this <;> omega)
  have hstrand : ∀ k : Fin m, (rowIdx w (.strand k 0) : ℕ) < size w - n := fun k => not_le.1
    fun h => by
      obtain ⟨k', -, hk'⟩ := (rowIdx_ge_iff w hnm _).1 h
      exact nomatch hk'
  -- the number of strands
  have hstrands : (D.braidStrands : ℤ) = (m : ℤ) + 1 := by
    have h := card_filter_rowsBefore_axis w hnm e (isLineShift_zero w (n := n)) fun _ => True
    rw [filter_true_of_mem (fun _ _ => trivial)] at h
    change D.braidStrands = _ at h
    have h1 : ((G.rowsBefore 0).filter fun _ => True).card = m := by
      rw [filter_true_of_mem (fun _ _ => trivial)]
      exact braidStrands_diagram w
    have h2 : (univ.filter fun b => SideMet n 0 e b ∧ True).card = 1 := by
      refine card_eq_one.2 ⟨e, ?_⟩
      ext b
      cases b <;> cases e <;> simp [SideMet]
    rw [h2, filter_true_of_mem (fun _ _ => trivial)] at h
    have h3 := braidStrands_diagram w
    change G.braidStrands = m at h3
    rw [h]
    exact_mod_cast congrArg (· + 1) h3
  -- the columns of the axis
  have hsideSum : ∑ u : Bool, ((D.rankBefore (axisSideCol w hnm u) (D.X (axisSideCol w hnm u)) : ℤ)
      + D.rankBefore ((axisSideCol w hnm u : ℕ) + 1) (D.O (axisSideCol w hnm u))) =
      4 * (m : ℤ) - n := by
    have hval : ∀ c c' : ℕ, IsLineShift w n c c' → c ≤ m → ∀ b,
        D.rankBefore c' (axisSideRow w (n := n) b) =
          c + (m - max c (if b then 0 else n)) + if b ∧ SideMet n c' e false then 1 else 0 := by
      intro c c' h hc b
      rw [rankBefore_axis w hnm e h]
      cases b
      · rw [hnone _ _ (by simp [axisSideRow])]
        simp only [axisSideRow, Bool.false_eq_true, if_false, false_and, le_refl, if_true]
        rw [card_cut_below w hc hnm]
      · simp only [axisSideRow, if_true, true_and]
        rw [if_neg (by omega), show size w + 1 - 1 = size w - 0 by omega,
          card_cut_below w hc (Nat.zero_le _)]
        congr 1
        exact hside false c' _ (fun _ => ⟨by simp only; omega, le_rfl⟩) rfl
    have h01 := isLineShift_succ w (n := n) (Nat.zero_le n)
    have hn1 := isLineShift_succ w (n := n) (le_refl n)
    have hn2 := isLineShift_add_two w (n := n) (le_refl n)
    rw [Fintype.sum_bool, axisDiagram_X_side, axisDiagram_X_side, axisDiagram_O_side,
      axisDiagram_O_side]
    rw [show ((axisSideCol w hnm true : Fin (size w + 2)) : ℕ) = n + 1 from rfl,
      show ((axisSideCol w hnm false : Fin (size w + 2)) : ℕ) = 0 from rfl,
      hval n (n + 1) hn1 hnm, hval n (n + 1 + 1) hn2 hnm,
      hval 0 0 (isLineShift_zero w) (Nat.zero_le m), hval 0 (0 + 1) h01 (Nat.zero_le m)]
    cases e <;> simp [SideMet] <;> omega
  -- the old columns
  have hold : ∑ j : Fin (size w), ((D.rankBefore (axisCol w (n := n) j)
        (D.X (axisCol w (n := n) j)) : ℤ) +
      D.rankBefore ((axisCol w (n := n) j : ℕ) + 1) (D.O (axisCol w (n := n) j))) =
      windowSum w n + ∑ j : Fin n, (((m - 1 + if e then 1 else 0 : ℕ) : ℤ) + ((j : ℕ) : ℤ)) +
        if e then 0 else (n : ℤ) := by
    have hterm : ∀ j : Fin (size w), (D.rankBefore (axisCol w (n := n) j)
          (D.X (axisCol w (n := n) j)) : ℤ) +
        D.rankBefore ((axisCol w (n := n) j : ℕ) + 1) (D.O (axisCol w (n := n) j)) =
        (if n ≤ (j : ℕ) then (G.rankBefore j (G.X j) : ℤ) + G.rankBefore ((j : ℕ) + 1) (G.O j)
          else 0) +
        (if (j : ℕ) < n then ((m - 1 + if e then 1 else 0 : ℕ) : ℤ) + ((j : ℕ) : ℤ) else 0) +
        if size w - n ≤ (G.O j : ℕ) then (if e then 0 else 1 : ℤ) else 0 := by
      intro j
      obtain ⟨c, rfl⟩ := (colIdx w).surjective j
      rw [axisDiagram_O, axisDiagram_X]
      by_cases hj : (colIdx w c : ℕ) < n
      · obtain ⟨k, hk, rfl⟩ := (colIdx_lt_iff w hnm c).1 hj
        have hv := colIdx_left_val w k
        have hs := hstrand k
        rw [if_neg (by omega), if_pos hj, diagram_O, diagram_X, rowO, rowX,
          show ((axisCol w (n := n) (colIdx w (.left k)) : Fin (size w + 2)) : ℕ) = k + 1 by
            simp only [axisCol, hv, if_pos hk],
          rankBefore_axis w hnm e (isLineShift_succ w hk.le),
          rankBefore_axis w hnm e (isLineShift_succ w (show (k : ℕ) + 1 ≤ n by omega)),
          hnone _ (axisRow w (n := n) (rowIdx w (.strand k 0)))
            (by simp only [axisRow, if_pos hs]; omega),
          hside false _ (axisRow w (n := n) (rowIdx w (.top k)))
            (fun _ => by simp only [axisRow, rowIdx_top_val]; split_ifs <;> omega) rfl]
        simp only [axisRow, rowIdx_top_val, if_pos hs, if_pos hs.le]
        rw [if_neg (show ¬ size w - 1 - (k : ℕ) < size w - n by omega),
          if_neg (show ¬ size w - 1 - (k : ℕ) + 1 ≤ size w - n by omega),
          show size w - 1 - (k : ℕ) + 1 - 1 =
          size w - ((k : ℕ) + 1) by omega, card_cut_below w k.isLt.le k.isLt,
          if_neg (show ¬ size w - n ≤ (rowIdx w (.strand k 0) : ℕ) by omega)]
        have hO : ((G.rowsBefore ((k : ℕ) + 1)).filter
            fun r : Fin (size w) => (r : ℕ) < (rowIdx w (.strand k 0) : ℕ)).card = k :=
          rankBefore_left_O w k
        rw [hO, hv]
        cases e <;> simp [SideMet] <;> omega
      · have hv : ((axisCol w (n := n) (colIdx w c) : Fin (size w + 2)) : ℕ) =
            (colIdx w c : ℕ) + 2 := by simp only [axisCol, if_neg hj]
        have hX : (G.X (colIdx w c) : ℕ) < size w - n := not_le.1 fun h => by
          rw [hG, diagram_X] at h
          obtain ⟨k, hk, hx⟩ := (rowIdx_ge_iff w hnm _).1 h
          have : c = .left k := by rw [← colX_rowX w (crossings w) c, hx, colX]
          exact hj (by rw [this, colIdx_left_val]; exact hk)
        rw [if_pos (not_lt.1 hj), if_neg hj, hv,
          show (colIdx w c : ℕ) + 2 + 1 = (colIdx w c : ℕ) + 1 + 2 from rfl,
          rankBefore_axis w hnm e (isLineShift_add_two w (not_lt.1 hj)),
          rankBefore_axis w hnm e (isLineShift_add_two w (show n ≤ (colIdx w c : ℕ) + 1 by omega)),
          hnone _ _ (by simp only [axisRow, ← hG, if_pos hX]; omega)]
        simp only [axisRow, ← hG, if_pos hX, if_pos hX.le]
        by_cases hO : (G.O (colIdx w c) : ℕ) < size w - n
        · rw [hnone _ _ (by simp only [if_pos hO]; omega)]
          simp only [if_pos hO, if_pos hO.le, if_neg (not_le.2 hO)]
          simp only [Diagram.rankBefore, Fin.lt_def]
          push_cast
          ring
        · rw [hside false _ _ (fun _ => by simp only [if_neg hO]; omega) rfl]
          simp only [if_neg hO, if_pos (not_lt.1 hO)]
          rw [if_neg (by omega), Nat.add_sub_cancel]
          simp only [Diagram.rankBefore, Fin.lt_def]
          cases e <;> simp [SideMet, show n < (colIdx w c : ℕ) + 2 by omega]
          all_goals ring
    rw [sum_congr rfl fun j _ => hterm j, sum_add_distrib, sum_add_distrib]
    congr 1
    · congr 1
      rw [Fin.sum_univ_eq_sum_range (fun j => if j < n then
        ((m - 1 + if e then 1 else 0 : ℕ) : ℤ) + (j : ℤ) else 0) (size w),
        Fin.sum_univ_eq_sum_range (fun j => ((m - 1 + if e then 1 else 0 : ℕ) : ℤ) + (j : ℤ)) n,
        ← sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext a
      simp only [mem_filter, mem_range]
      omega
    · rw [Equiv.sum_comp G.O fun r => if size w - n ≤ (r : ℕ) then (if e then 0 else 1 : ℤ) else 0,
        Fin.sum_univ_eq_sum_range (fun r => if size w - n ≤ r then (if e then 0 else 1 : ℤ) else 0)
          (size w), ← sum_filter, sum_const]
      have : (range (size w)).filter (fun r => size w - n ≤ r) = Ico (size w - n) (size w) := by
        ext a
        simp only [mem_filter, mem_range, mem_Ico]
        omega
      rw [this, Nat.card_Ico, show size w - (size w - n) = n by omega]
      cases e <;> simp
  -- the points of the state
  set S := axisSplit w hnm with hS
  have hbij : Function.Bijective (Sum.elim S.col S.col') := by
    refine ⟨?_, fun c => (S.cover c).elim (fun ⟨i, hi⟩ => ⟨.inl i, hi⟩)
      fun ⟨j, hj⟩ => ⟨.inr j, hj⟩⟩
    rintro (a | a) (b | b) h
    · exact congrArg _ (S.col.injective h)
    · exact absurd h (S.ne a b)
    · exact absurd h.symm (S.ne b a)
    · exact congrArg _ (S.col'.injective h)
  have hpoints : ∑ c : Fin (size w + 2), (D.rankBefore c (S.lift x₀ v c) : ℤ) =
      (∑ i : Fin (n + 1),
        (((i : ℕ) + (m - max (i : ℕ) (n - (x₀ i : ℕ))) + if e then 1 else 0 : ℕ) : ℤ)) +
      ∑ i : Fin (size w - n + 1),
        (G.rankBefore (outerLine n i) ⟨(v i : ℕ), by omega⟩ : ℤ) := by
    rw [← Fintype.sum_bijective _ hbij _ _ fun _ => rfl, Fintype.sum_sum_type]
    congr 1 <;> refine sum_congr rfl fun i _ => congrArg Nat.cast ?_
    · simp only [Sum.elim_inl, S.lift_col]
      have hi := i.isLt
      have hr := (x₀ i).isLt
      rw [hS, axisSplit_col_val, rankBefore_axis w hnm e (isLineShift_succ w (by omega)),
        hside false _ _ (fun _ => by rw [axisSplit_row_val]; omega) rfl, axisSplit_row_val,
        if_neg (by omega),
        show size w - n + 1 + (x₀ i : ℕ) - 1 = size w - (n - (x₀ i : ℕ)) by omega,
        card_cut_below w (by omega) (by omega)]
      congr 1
      cases e <;> simp [SideMet] <;> omega
    · simp only [Sum.elim_inr, S.lift_col']
      have hi := (v i).isLt
      have hline : IsLineShift w n (outerLine n i) (S.col' i : ℕ) := by
        rw [hS, axisSplit_col'_val, outerLine]
        split_ifs
        · exact isLineShift_zero w
        · rw [show (i : ℕ) + n + 1 = (i : ℕ) + n - 1 + 2 by omega]
          exact isLineShift_add_two w (by omega)
      rw [rankBefore_axis w hnm e hline, hnone _ _ (by rw [hS, axisSplit_row'_val]; omega),
        add_zero, hS, axisSplit_row'_val, if_pos (by omega)]
      rfl
  rw [D.two_mul_totalAlexander, Diagram.stateSumExponent_eq, hstrands, hpoints,
    ← (axisColEquiv w hnm).sum_comp, Fintype.sum_sum_type]
  rw [show (∑ a : Fin (size w), ((D.rankBefore (axisColEquiv w hnm (.inl a))
        (D.X (axisColEquiv w hnm (.inl a))) : ℤ) +
      D.rankBefore ((axisColEquiv w hnm (.inl a) : ℕ) + 1)
        (D.O (axisColEquiv w hnm (.inl a))))) = _ from hold,
    show (∑ a : Bool, ((D.rankBefore (axisColEquiv w hnm (.inr a))
        (D.X (axisColEquiv w hnm (.inr a))) : ℤ) +
      D.rankBefore ((axisColEquiv w hnm (.inr a) : ℕ) + 1)
        (D.O (axisColEquiv w hnm (.inr a))))) = _ from hsideSum]
  ring

end BraidGrid

end Grid
