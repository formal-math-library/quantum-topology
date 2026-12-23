/-
The states of greatest count inside the rectangle of the axis.
-/
import Canon.Grid.Grading
import Canon.Lemmas.Grid.GradingRect
import Canon.Lemmas.FloerLinks.Detection.LayerCount.TwistedLayer
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisGrid
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedFold
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.Split

/-!
# The extreme slice of the grid with the axis

The Alexander grading of the axis counts, up to a constant and the direction of the axis, the
points of a state inside its rectangle (`Grid.BraidGrid.alexander_axisComponent_sub`).  There are
at most `n + 1` of them; the states with that many respect the division of the circles in those
inside and those outside (`Grid.BraidGrid.axisSplit`).  On the circles inside, the blocks with
marks are the last column, the last row and the falling diagonal; on those outside, they are
those of the fused designed grid and the corner block (`Grid.BraidGrid.axisOuterCells`).

## Main declarations

* `Grid.BraidGrid.axisCount`, `Grid.BraidGrid.alexander_axisComponent_sub`.
* `Grid.BraidGrid.InAxisSlice`, `Grid.BraidGrid.axisSplit`.
* `Grid.BraidGrid.axisInnerCells`, `Grid.BraidGrid.axisOuterCells`.
-/

open Finset Function FloerLinks.Detection

namespace FloerLinks.GrigsbyNi

/-- Against the diagonal pairs of corners of a box, the two symmetrised counts of a point differ
by two inside and agree outside. -/
theorem box_count {L R B T : ℕ} (hLR : L < R) (hBT : B < T) (i v : ℕ) :
    ((if i ≤ L ∧ v ≤ B then 1 else 0) + (if L < i ∧ B < v then 1 else 0) +
      (if i ≤ R ∧ v ≤ T then 1 else 0) + (if R < i ∧ T < v then 1 else 0) : ℤ) -
      ((if i ≤ L ∧ v ≤ T then 1 else 0) + (if L < i ∧ T < v then 1 else 0) +
        (if i ≤ R ∧ v ≤ B then 1 else 0) + (if R < i ∧ B < v then 1 else 0)) =
      2 * if (L < i ∧ i ≤ R) ∧ B < v ∧ v ≤ T then 1 else 0 := by
  have key : ∀ {p q : Prop} [Decidable p] [Decidable q], (if p ∧ q then 1 else 0 : ℤ) =
      (if p then 1 else 0) * (if q then 1 else 0) := by
    intro p q _ _; split_ifs <;> simp_all
  simp only [key]
  rcases (show i ≤ L ∨ (L < i ∧ i ≤ R) ∨ R < i by omega) with hi | hi | hi <;>
    rcases (show v ≤ B ∨ (B < v ∧ v ≤ T) ∨ T < v by omega) with hv | hv | hv <;>
    split_ifs <;> omega

end FloerLinks.GrigsbyNi

namespace Grid

/-- The index of a point between two successive given circles. -/
theorem fuseIndex_eq {N q : ℕ} (ι : Fin (q + 1) ↪o Fin N) {c : Fin N} {i : Fin (q + 1)}
    (h₁ : ι i ≤ c) (h₂ : ∀ i' : Fin (q + 1), i < i' → c < ι i') : fuseIndex ι c = i := by
  have h := le_iff_le_fuseIndex ι ((ι.monotone (Fin.zero_le i)).trans h₁)
  refine le_antisymm (not_lt.1 fun hlt => ?_) ((h i).1 h₁)
  exact absurd ((h _).2 le_rfl) (not_le.2 (h₂ _ hlt))

/-- The block weights of the cells forbidden in `Q` forbid the blocks meeting `Q`. -/
theorem fuseWeight_forbidWeight {N q : ℕ} {k : Type*} [Field k] (ι κ : Fin (q + 1) ↪o Fin N)
    (Q : Set (Fin N × Fin N)) :
    fuseWeight ι κ (forbidWeight Q (1 : Fin N × Fin N → k)) =
      forbidWeight ((fun z => (fuseIndex ι z.1, fuseIndex κ z.2)) '' Q) 1 := by
  classical
  funext b
  rw [fuseWeight, forbidWeight, forbidWeight]
  by_cases hb : b ∈ (fun z => (fuseIndex ι z.1, fuseIndex κ z.2)) '' Q
  · obtain ⟨z, hz, rfl⟩ := hb
    rw [Set.indicator_of_notMem (show (fuseIndex ι z.1, fuseIndex κ z.2) ∉
        ((fun z => (fuseIndex ι z.1, fuseIndex κ z.2)) '' Q)ᶜ from fun h => h ⟨z, hz, rfl⟩),
      prod_eq_zero (mem_filter.2 ⟨mem_univ z, rfl, rfl⟩)]
    exact Set.indicator_of_notMem (Set.notMem_compl_iff.2 hz) _
  · rw [Set.indicator_of_mem (show b ∈ _ᶜ from hb), Pi.one_apply]
    refine prod_eq_one fun z hz => ?_
    obtain ⟨h1, h2⟩ := (mem_filter.1 hz).2
    rw [Set.indicator_of_mem (show z ∈ Qᶜ from fun h => hb ⟨z, h, Prod.ext h1 h2⟩), Pi.one_apply]

namespace BraidGrid

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hnm : n ≤ m)

/-- The component of the axis. -/
noncomputable def axisComponent (r : Fin w.length → Bool) (e : Bool) :
    (axisDiagram w hnm r e).Component :=
  (axisDiagram w hnm r e).comp (axisSideCol w hnm false)

/-- The number of points of a state inside the rectangle of the axis. -/
def axisCount (n : ℕ) (x : Equiv.Perm (Fin (size w + 2))) : ℕ :=
  (univ.filter fun c : Fin (size w + 2) =>
    (1 ≤ (c : ℕ) ∧ (c : ℕ) ≤ n + 1) ∧ size w - n < (x c : ℕ)).card

/-- The axis runs through the two new columns alone. -/
theorem columns_axisComponent (r : Fin w.length → Bool) (e : Bool) :
    (axisDiagram w hnm r e).columns (axisComponent w hnm r e) =
      {axisSideCol w hnm false, axisSideCol w hnm true} := by
  set G := axisDiagram w hnm r e
  ext i
  rw [G.mem_columns, mem_insert, mem_singleton]
  constructor
  · intro h
    have h' : G.next.SameCycle (axisSideCol w hnm false) i := (Quotient.exact h).symm
    obtain ⟨k, rfl⟩ := h'.exists_nat_pow_eq
    clear h h'
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with ih | ih <;> rw [ih, axisDiagram_next_side]
      · exact Or.inr rfl
      · exact Or.inl rfl
  · rintro (rfl | rfl)
    · rfl
    · refine (Quotient.sound ?_ : G.comp (axisSideCol w hnm true) = _)
      have := (Equiv.Perm.SameCycle.refl G.next (axisSideCol w hnm false)).apply_left
      rw [axisDiagram_next_side] at this
      exact this

/-- **The Alexander grading of the axis** is the count of the points inside, up to a constant and
the direction. -/
theorem alexander_axisComponent_sub (r : Fin w.length → Bool) (e : Bool)
    (x y : Equiv.Perm (Fin (size w + 2))) :
    (axisDiagram w hnm r e).alexander x (axisComponent w hnm r e) -
        (axisDiagram w hnm r e).alexander y (axisComponent w hnm r e) =
      (if e then -1 else 1) * ((axisCount w n x : ℚ) - axisCount w n y) := by
  have hne : axisSideCol w hnm false ≠ axisSideCol w hnm true := by
    simp [axisSideCol, Fin.ext_iff]
  have hle := cut_le_size w hnm
  have key : ∀ z : Equiv.Perm (Fin (size w + 2)),
      symPairCount (statePointsB z) (markPoints (axisDiagram w hnm r e).X
          ((axisDiagram w hnm r e).columns (axisComponent w hnm r e))) -
        symPairCount (statePointsB z) (markPoints (axisDiagram w hnm r e).O
          ((axisDiagram w hnm r e).columns (axisComponent w hnm r e))) =
      (if e then -2 else 2) * (axisCount w n z : ℤ) := by
    intro z
    rw [columns_axisComponent, symPairCount, symPairCount]
    simp only [pairCount_statePoints_markPoints, pairCount_markPoints_statePoints, sum_pair hne,
      axisDiagram_X_side, axisDiagram_O_side]
    rw [axisCount, Finset.natCast_card_filter, Finset.mul_sum]
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hT : (z i : ℕ) ≤ size w + 1 := by have := (z i).isLt; omega
    have hbox := FloerLinks.GrigsbyNi.box_count (L := 0) (R := n + 1) (B := size w - n)
      (T := size w + 1) (by omega) (by omega) (i : ℕ) (z i : ℕ)
    have hin : (0 < (i : ℕ) ∧ (i : ℕ) ≤ n + 1) ∧ size w - n < (z i : ℕ) ∧ (z i : ℕ) ≤ size w + 1 ↔
        (1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ n + 1) ∧ size w - n < (z i : ℕ) := by omega
    simp only [hin] at hbox
    cases e <;>
      simp only [axisSideCol, axisSideRow, Fin.le_def, Fin.lt_def, Bool.not_false, Bool.not_true,
        Bool.false_xor, Bool.true_xor, Bool.false_eq_true, if_true, if_false] <;>
      linarith
  have hx := key x
  have hy := key y
  rw [Diagram.alexander, Diagram.alexander, Rat.mkRat_eq_div, Rat.mkRat_eq_div]
  generalize symPairCount (statePointsB x) _ = a, symPairCount (statePointsB x) _ = a',
    symPairCount (statePointsB y) _ = b, symPairCount (statePointsB y) _ = b' at hx hy ⊢
  have hx' := congrArg (fun t : ℤ => (t : ℚ)) hx
  have hy' := congrArg (fun t : ℤ => (t : ℚ)) hy
  cases e <;> simp only [Bool.false_eq_true, if_true, if_false] at hx' hy' ⊢ <;>
    push_cast at hx' hy' ⊢ <;> linarith

/-- The states with every circle inside joined to one inside. -/
def InAxisSlice (n : ℕ) (x : Equiv.Perm (Fin (size w + 2))) : Prop :=
  ∀ c : Fin (size w + 2), 1 ≤ (c : ℕ) → (c : ℕ) ≤ n + 1 → size w - n < (x c : ℕ)

/-- The circles inside are `n + 1`. -/
theorem card_insideCols (h : n ≤ size w) :
    (univ.filter fun c : Fin (size w + 2) => 1 ≤ (c : ℕ) ∧ (c : ℕ) ≤ n + 1).card = n + 1 := by
  rw [card_eq_of_equiv_fin (n := n + 1)]
  exact
    { toFun := fun c => ⟨(c : Fin (size w + 2)) - 1, by have := (mem_filter.1 c.2).2; omega⟩
      invFun := fun i => ⟨⟨i + 1, by omega⟩, mem_filter.2 ⟨mem_univ _, by simp; omega⟩⟩
      left_inv := fun c => by
        have := (mem_filter.1 c.2).2
        exact Subtype.ext (Fin.ext (by simp; omega))
      right_inv := fun i => Fin.ext (by simp) }

include hnm in
/-- There are at most `n + 1` points inside. -/
theorem axisCount_le (x : Equiv.Perm (Fin (size w + 2))) : axisCount w n x ≤ n + 1 := by
  refine le_trans (card_le_card fun c hc => ?_) (card_insideCols w (cut_le_size w hnm)).le
  exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.1⟩

include hnm in
/-- The slice is that of the greatest count. -/
theorem inAxisSlice_iff (x : Equiv.Perm (Fin (size w + 2))) :
    InAxisSlice w n x ↔ axisCount w n x = n + 1 := by
  constructor
  · intro h
    refine Eq.trans ?_ (card_insideCols w (cut_le_size w hnm))
    rw [axisCount]
    congr 1
    ext c
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun hc => hc.1, fun hc => ⟨hc, h c hc.1 hc.2⟩⟩
  · intro h c hc₁ hc₂
    have he : (univ.filter fun c : Fin (size w + 2) =>
        (1 ≤ (c : ℕ) ∧ (c : ℕ) ≤ n + 1) ∧ size w - n < (x c : ℕ)) =
        univ.filter fun c : Fin (size w + 2) => 1 ≤ (c : ℕ) ∧ (c : ℕ) ≤ n + 1 :=
      eq_of_subset_of_card_le (fun c hc => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hc).2.1⟩)
        (by rw [card_insideCols w (cut_le_size w hnm)]; exact h.ge)
    have : c ∈ univ.filter fun c : Fin (size w + 2) => 1 ≤ (c : ℕ) ∧ (c : ℕ) ≤ n + 1 :=
      mem_filter.2 ⟨mem_univ _, hc₁, hc₂⟩
    rw [← he] at this
    exact (mem_filter.1 this).2.2

/-- The division of the circles in those inside the rectangle and those outside. -/
noncomputable def axisSplit : CircleSplit (size w + 2) n (size w - n) where
  col := OrderEmbedding.ofStrictMono
    (fun i => ⟨i + 1, by have := cut_le_size w hnm; omega⟩)
    fun i j h => by simp only [Fin.lt_def] at h ⊢; omega
  row := OrderEmbedding.ofStrictMono
    (fun i => ⟨size w - n + 1 + i, by have := cut_le_size w hnm; omega⟩)
    fun i j h => by simp only [Fin.lt_def] at h ⊢; omega
  col' := OrderEmbedding.ofStrictMono
    (fun j => ⟨if (j : ℕ) = 0 then 0 else j + n + 1, by
      have := cut_le_size w hnm; split_ifs <;> omega⟩)
    fun i j h => by
      simp only [Fin.lt_def] at h ⊢
      split_ifs <;> omega
  row' := OrderEmbedding.ofStrictMono (fun j => ⟨j, by omega⟩) fun i j h => h
  base :=
    { toFun := fun c => ⟨if (c : ℕ) = 0 then 0 else if (c : ℕ) ≤ n + 1 then size w - n + c
          else c - n - 1, by have := cut_le_size w hnm; split_ifs <;> omega⟩
      invFun := fun i => ⟨if (i : ℕ) = 0 then 0 else if (i : ℕ) ≤ size w - n then i + n + 1
          else i - (size w - n), by have := cut_le_size w hnm; split_ifs <;> omega⟩
      left_inv := fun c => Fin.ext (by
        have := cut_le_size w hnm
        have := c.isLt
        simp only
        grind)
      right_inv := fun i => Fin.ext (by
        have := cut_le_size w hnm
        have := i.isLt
        simp only
        grind) }
  base_col i := Fin.ext (by
    show (if (i : ℕ) + 1 = 0 then 0 else if (i : ℕ) + 1 ≤ n + 1 then size w - n + ((i : ℕ) + 1)
      else (i : ℕ) + 1 - n - 1) = size w - n + 1 + i
    have := i.isLt
    rw [if_neg (by omega), if_pos (by omega)]
    omega)
  base_col' j := Fin.ext (by
    show (if (if (j : ℕ) = 0 then 0 else (j : ℕ) + n + 1) = 0 then 0
      else if (if (j : ℕ) = 0 then 0 else (j : ℕ) + n + 1) ≤ n + 1
        then size w - n + (if (j : ℕ) = 0 then 0 else (j : ℕ) + n + 1)
      else (if (j : ℕ) = 0 then 0 else (j : ℕ) + n + 1) - n - 1) = j
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
    · simp [hj]
    · rw [if_neg hj.ne', if_neg (by omega), if_neg (by omega)]
      omega)
  ne i j h := by
    have h : (i : ℕ) + 1 = if (j : ℕ) = 0 then 0 else (j : ℕ) + n + 1 := congrArg Fin.val h
    have := i.isLt
    split_ifs at h; omega
  cover c := by
    by_cases hc : 1 ≤ (c : ℕ) ∧ (c : ℕ) ≤ n + 1
    · exact Or.inl ⟨⟨c - 1, by omega⟩, Fin.ext (show (c : ℕ) - 1 + 1 = c by omega)⟩
    · have := cut_le_size w hnm
      refine Or.inr ⟨⟨if (c : ℕ) = 0 then 0 else c - n - 1, by split_ifs <;> omega⟩, Fin.ext ?_⟩
      show (if (if (c : ℕ) = 0 then 0 else (c : ℕ) - n - 1) = 0 then 0
        else (if (c : ℕ) = 0 then 0 else (c : ℕ) - n - 1) + n + 1) = c
      rcases Nat.eq_zero_or_pos (c : ℕ) with h0 | h0
      · simp [h0]
      · rw [if_neg h0.ne', if_neg (by omega)]
        omega

/-- A circle inside. -/
theorem axisSplit_col_val (i : Fin (n + 1)) : ((axisSplit w hnm).col i : ℕ) = i + 1 := rfl

/-- A row inside. -/
theorem axisSplit_row_val (i : Fin (n + 1)) :
    ((axisSplit w hnm).row i : ℕ) = size w - n + 1 + i := rfl

/-- A circle outside. -/
theorem axisSplit_col'_val (j : Fin (size w - n + 1)) :
    ((axisSplit w hnm).col' j : ℕ) = if (j : ℕ) = 0 then 0 else j + n + 1 := rfl

/-- A row outside. -/
theorem axisSplit_row'_val (j : Fin (size w - n + 1)) : ((axisSplit w hnm).row' j : ℕ) = j := rfl

/-- **The states of the slice are the pairs of states of the two parts.** -/
theorem inAxisSlice_iff_exists (x : Equiv.Perm (Fin (size w + 2))) :
    InAxisSlice w n x ↔ ∃ u v, x = (axisSplit w hnm).lift u v := by
  set D := axisSplit w hnm
  have hle := cut_le_size w hnm
  constructor
  · intro h
    have hi : ∀ i, (x (D.col i) : ℕ) - (size w - n + 1) < n + 1 := fun i => by
      have := (x (D.col i)).isLt
      omega
    have hin : ∀ i, size w - n < (x (D.col i) : ℕ) := fun i =>
      h _ (by rw [axisSplit_col_val]; omega) (by rw [axisSplit_col_val]; omega)
    let u : Fin (n + 1) → Fin (n + 1) := fun i => ⟨_, hi i⟩
    have hu : Injective u := fun a b hab => by
      have h1 := congrArg Fin.val hab
      simp only [u] at h1
      have := hin a
      have := hin b
      exact D.col.injective (x.injective (Fin.ext (by omega)))
    let ue := Equiv.ofBijective u (Finite.injective_iff_bijective.1 hu)
    have hout : ∀ j, (x (D.col' j) : ℕ) < size w - n + 1 := fun j => by
      by_contra hj
      obtain ⟨i, hi'⟩ := ue.surjective ⟨(x (D.col' j) : ℕ) - (size w - n + 1), by
        have := (x (D.col' j)).isLt; omega⟩
      have h1 := congrArg Fin.val hi'
      simp only [ue, u, Equiv.ofBijective_apply] at h1
      have := hin i
      exact D.ne i j (x.injective (Fin.ext (by omega)))
    let v : Fin (size w - n + 1) → Fin (size w - n + 1) := fun j => ⟨_, hout j⟩
    have hv : Injective v := fun a b hab => by
      have h1 := congrArg Fin.val hab
      simp only [v] at h1
      exact D.col'.injective (x.injective (Fin.ext h1))
    refine ⟨ue, Equiv.ofBijective v (Finite.injective_iff_bijective.1 hv), Equiv.ext fun c => ?_⟩
    rcases D.cover c with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [D.lift_col]
      refine Fin.ext ?_
      rw [axisSplit_row_val]
      have := hin i
      simp only [ue, u, Equiv.ofBijective_apply]
      omega
    · rw [D.lift_col']
      exact Fin.ext rfl
  · rintro ⟨u, v, rfl⟩ c hc₁ hc₂
    obtain ⟨i, rfl⟩ : ∃ i, D.col i = c := ⟨⟨(c : ℕ) - 1, by omega⟩, Fin.ext (by
      rw [axisSplit_col_val]; simp only; omega)⟩
    rw [D.lift_col, axisSplit_row_val]
    omega

/-- The block of a column on the circles inside. -/
theorem fuseIndex_col_val (c : Fin (size w + 2)) :
    (fuseIndex (axisSplit w hnm).col c : ℕ) =
      if 1 ≤ (c : ℕ) ∧ (c : ℕ) ≤ n then (c : ℕ) - 1 else n := by
  split_ifs with hc
  · rw [fuseIndex_eq _ (i := ⟨(c : ℕ) - 1, by omega⟩)]
    · rw [Fin.le_def, axisSplit_col_val]; simp only; omega
    · intro i' hi'; rw [Fin.lt_def, axisSplit_col_val]; rw [Fin.lt_def] at hi'; simp only at hi'
      omega
  · by_cases h0 : (c : ℕ) = 0
    · rw [fuseIndex_of_lt _ (by rw [Fin.lt_def, axisSplit_col_val, h0]; simp), Fin.val_last]
    · rw [fuseIndex_eq _ (i := Fin.last n), Fin.val_last]
      · rw [Fin.le_def, axisSplit_col_val, Fin.val_last]; omega
      · intro i' hi'; exact absurd hi' (not_lt.2 (Fin.le_last i'))

/-- The block of a row on the circles inside. -/
theorem fuseIndex_row_val (c : Fin (size w + 2)) :
    (fuseIndex (axisSplit w hnm).row c : ℕ) =
      if size w - n < (c : ℕ) then (c : ℕ) - (size w - n + 1) else n := by
  have := cut_le_size w hnm
  split_ifs with hc
  · rw [fuseIndex_eq _ (i := ⟨(c : ℕ) - (size w - n + 1), by omega⟩)]
    · rw [Fin.le_def, axisSplit_row_val]; simp only; omega
    · intro i' hi'; rw [Fin.lt_def, axisSplit_row_val]; rw [Fin.lt_def] at hi'; simp only at hi'
      omega
  · rw [fuseIndex_of_lt _ (by rw [Fin.lt_def, axisSplit_row_val]; simp; omega), Fin.val_last]

/-- The block of a column on the circles outside. -/
theorem fuseIndex_col'_val (c : Fin (size w + 2)) :
    (fuseIndex (axisSplit w hnm).col' c : ℕ) = (c : ℕ) - (n + 1) := by
  have := cut_le_size w hnm
  rw [fuseIndex_eq _ (i := ⟨(c : ℕ) - (n + 1), by omega⟩)]
  · rw [Fin.le_def, axisSplit_col'_val]; simp only; split_ifs <;> omega
  · intro i' hi'
    rw [Fin.lt_def] at hi'
    rw [Fin.lt_def, axisSplit_col'_val]
    simp only at hi'
    split_ifs <;> omega

/-- The block of a row on the circles outside. -/
theorem fuseIndex_row'_val (c : Fin (size w + 2)) :
    (fuseIndex (axisSplit w hnm).row' c : ℕ) = min (c : ℕ) (size w - n) := by
  rw [fuseIndex_eq _ (i := ⟨min (c : ℕ) (size w - n), by omega⟩)]
  · rw [Fin.le_def, axisSplit_row'_val]; simp only; omega
  · intro i' hi'
    rw [Fin.lt_def] at hi'
    rw [Fin.lt_def, axisSplit_row'_val]
    simp only at hi'
    omega

/-- The blocks with marks inside: the last column, the last row and the falling diagonal. -/
def axisInnerCells (n : ℕ) : Set (Fin (n + 1) × Fin (n + 1)) :=
  {p | (p.1 : ℕ) = n ∨ (p.2 : ℕ) = n ∨ (p.1 : ℕ) + p.2 + 1 = n}

include hnm in
/-- A closing arc of a cut position is one of the last rows, and only these are. -/
theorem rowIdx_ge_iff (x : Row w) :
    size w - n ≤ (rowIdx w x : ℕ) ↔ ∃ k : Fin m, (k : ℕ) < n ∧ x = .top k := by
  constructor
  · intro h
    have hlt := (rowIdx w x).isLt
    have hle := le_size w
    by_cases hm : size w - 1 - (rowIdx w x : ℕ) < m
    · refine ⟨⟨_, hm⟩, by simp only; omega, (rowIdx w).injective (Fin.ext ?_)⟩
      rw [rowIdx_top_val]
      simp only
      omega
    · exact absurd h (by omega)
  · rintro ⟨k, hk, rfl⟩
    rw [rowIdx_top_val]
    omega

include hnm in
/-- A left end of a cut position is one of the first columns, and only these are. -/
theorem colIdx_lt_iff (c : Col w) :
    (colIdx w c : ℕ) < n ↔ ∃ k : Fin m, (k : ℕ) < n ∧ c = .left k := by
  constructor
  · intro h
    refine ⟨⟨colIdx w c, by omega⟩, h, (colIdx w).injective (Fin.ext ?_)⟩
    rw [colIdx_left_val]
  · rintro ⟨k, hk, rfl⟩
    rw [colIdx_left_val]
    exact hk

/-- **The marks seen from the circles inside.** -/
theorem image_markCells_inner (r : Fin w.length → Bool) (e : Bool) :
    (fun z => (fuseIndex (axisSplit w hnm).col z.1, fuseIndex (axisSplit w hnm).row z.2)) ''
      (axisDiagram w hnm r e).markCells = axisInnerCells n := by
  have hle := cut_le_size w hnm
  have hmem : ∀ a i : Fin (size w + 2),
      ((axisDiagram w hnm r e).X a = i ∨ (axisDiagram w hnm r e).O a = i) →
        (a, i) ∈ (axisDiagram w hnm r e).markCells := fun a i h => by
    rcases h with rfl | rfl <;> simp [Diagram.markCells]
  ext p
  constructor
  · rintro ⟨⟨a, i⟩, hz, rfl⟩
    simp only [axisInnerCells, Set.mem_ofPred_eq, fuseIndex_col_val, fuseIndex_row_val]
    have hz' : i = (axisDiagram w hnm r e).X a ∨ i = (axisDiagram w hnm r e).O a := by
      simpa [Diagram.markCells, eq_comm] using hz
    obtain ⟨j | u, rfl⟩ := (axisColEquiv w hnm).surjective a
    swap
    · left
      rw [show (axisColEquiv w hnm) (Sum.inr u) = axisSideCol w hnm u from rfl, if_neg]
      simp only [axisSideCol]
      split_ifs <;> omega
    obtain ⟨c, rfl⟩ := (colIdx w).surjective j
    by_cases hc : (colIdx w c : ℕ) < n
    swap
    · left
      rw [show (axisColEquiv w hnm) (Sum.inl (colIdx w c)) = axisCol w (n := n) (colIdx w c)
        from rfl, if_neg]
      simp only [axisCol]
      split_ifs; omega
    obtain ⟨k, hk, rfl⟩ := (colIdx_lt_iff w hnm c).1 hc
    rw [show (axisColEquiv w hnm) (Sum.inl (colIdx w (.left k))) =
      axisCol w (n := n) (colIdx w (.left k)) from rfl] at hz' ⊢
    rw [axisDiagram_X, axisDiagram_O, diagram_X, diagram_O] at hz'
    rcases hz' with rfl | rfl
    · right; right
      simp only [rowX, axisRow, axisCol, colIdx_left_val, rowIdx_top_val]
      split_ifs <;> omega
    · right; left
      have hlt : (rowIdx w (.strand k 0) : ℕ) < size w - n := not_le.1 fun h => by
        obtain ⟨k', -, hk'⟩ := (rowIdx_ge_iff w hnm _).1 h
        exact nomatch hk'
      rw [show rowO w (.left k) = .strand k 0 from rfl]
      have hv : (axisRow w (n := n) (rowIdx w (.strand k 0)) : ℕ) = rowIdx w (.strand k 0) :=
        if_pos hlt
      rw [if_neg (by rw [hv]; omega)]
  · intro hp
    obtain ⟨a, b⟩ := p
    have ha := a.isLt
    have hb := b.isLt
    suffices ∃ a' i', (a', i') ∈ (axisDiagram w hnm r e).markCells ∧
        (fuseIndex (axisSplit w hnm).col a' : ℕ) = a ∧
        (fuseIndex (axisSplit w hnm).row i' : ℕ) = b by
      obtain ⟨a', i', h1, h2, h3⟩ := this
      exact ⟨(a', i'), h1, Prod.ext (Fin.ext h2) (Fin.ext h3)⟩
    simp only [axisInnerCells, Set.mem_ofPred_eq] at hp
    simp only [fuseIndex_col_val, fuseIndex_row_val]
    by_cases han : (a : ℕ) = n
    · by_cases hbn : (b : ℕ) = n
      · refine ⟨axisSideCol w hnm false, _, hmem _ _ (Or.inl rfl), ?_⟩
        rw [axisDiagram_X_side]
        cases e <;> simp only [axisSideCol, axisSideRow, Bool.false_eq_true, if_true, if_false,
          Bool.xor_false] <;>
          constructor <;> split_ifs <;> omega
      · refine ⟨axisCol w (n := n) (colIdx w (.right ⟨n - 1 - b, by omega⟩)), _,
          hmem _ _ (Or.inr rfl), ?_⟩
        rw [axisDiagram_O, diagram_O]
        have hge : n ≤ (colIdx w (.right ⟨n - 1 - b, by omega⟩ : Col w) : ℕ) := not_lt.1 fun h => by
          obtain ⟨k', -, hk'⟩ := (colIdx_lt_iff w hnm _).1 h
          exact nomatch hk'
        simp only [rowO, axisCol, axisRow, rowIdx_top_val]
        constructor <;> split_ifs <;> omega
    · by_cases hbn : (b : ℕ) = n
      · refine ⟨axisCol w (n := n) (colIdx w (.left ⟨a, by omega⟩)), _,
          hmem _ _ (Or.inr rfl), ?_⟩
        rw [axisDiagram_O, diagram_O]
        have hlt : (rowIdx w (.strand ⟨a, by omega⟩ 0) : ℕ) < size w - n := not_le.1 fun h => by
          obtain ⟨k', -, hk'⟩ := (rowIdx_ge_iff w hnm _).1 h
          exact nomatch hk'
        rw [show rowO w (.left ⟨a, by omega⟩) = .strand ⟨a, by omega⟩ 0 from rfl]
        have hv : (axisRow w (n := n) (rowIdx w (.strand ⟨a, by omega⟩ 0)) : ℕ) =
            rowIdx w (.strand ⟨a, by omega⟩ 0) := if_pos hlt
        refine ⟨?_, by rw [if_neg (by rw [hv]; omega), hbn]⟩
        simp only [axisCol, colIdx_left_val]
        split_ifs <;> omega
      · refine ⟨axisCol w (n := n) (colIdx w (.left ⟨a, by omega⟩)), _,
          hmem _ _ (Or.inl rfl), ?_⟩
        rw [axisDiagram_X, diagram_X]
        simp only [rowX, axisCol, axisRow, colIdx_left_val, rowIdx_top_val]
        constructor <;> split_ifs <;> omega

variable (hn : 0 < n)

/-- The blocks with marks outside: those of the fused designed grid and the corner block. -/
noncomputable def axisOuterCells (r : Fin w.length → Bool) :
    Set (Fin (size w - n + 1) × Fin (size w - n + 1)) :=
  insert (0, Fin.last _)
    ((fun z => (fuseIndex (keptCol w hn hnm) z.1, fuseIndex (keptRow w hn hnm) z.2)) ''
      (diagram w r).markCells)

/-- The block of a column in the fused designed grid. -/
theorem fuseIndex_keptCol_val (j : Fin (size w)) :
    (fuseIndex (keptCol w hn hnm) j : ℕ) = if (j : ℕ) < n then 0 else j + 1 - n := by
  rw [fuseIndex_keptCol w hn hnm, val_colFold]
  split_ifs <;> omega

/-- The block of a row in the fused designed grid. -/
theorem fuseIndex_keptRow_val (i : Fin (size w)) :
    (fuseIndex (keptRow w hn hnm) i : ℕ) = min (i : ℕ) (size w - n) := by
  rw [fuseIndex_keptRow w hn hnm, val_rowFold, Nat.add_sub_cancel]

/-- **The marks seen from the circles outside.** -/
theorem image_markCells_outer (r : Fin w.length → Bool) (e : Bool) :
    (fun z => (fuseIndex (axisSplit w hnm).col' z.1, fuseIndex (axisSplit w hnm).row' z.2)) ''
      (axisDiagram w hnm r e).markCells = axisOuterCells w hnm hn r := by
  have hle := cut_le_size w hnm
  -- an old cell is seen in the block that the fused designed grid gives it
  have hold : ∀ j i : Fin (size w),
      (fuseIndex (axisSplit w hnm).col' (axisCol w (n := n) j),
        fuseIndex (axisSplit w hnm).row' (axisRow w (n := n) i)) =
      (fuseIndex (keptCol w hn hnm) j, fuseIndex (keptRow w hn hnm) i) := fun j i => by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [fuseIndex_col'_val, fuseIndex_keptCol_val]
      simp only [axisCol]
      split_ifs <;> omega
    · rw [fuseIndex_row'_val, fuseIndex_keptRow_val]
      simp only [axisRow]
      split_ifs <;> omega
  have hside : ∀ u v : Bool,
      (fuseIndex (axisSplit w hnm).col' (axisSideCol w hnm u),
        fuseIndex (axisSplit w hnm).row' (axisSideRow w (n := n) v)) =
      ((0, Fin.last _) : Fin (size w - n + 1) × Fin (size w - n + 1)) := fun u v => by
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · rw [fuseIndex_col'_val]
      simp only [axisSideCol, Fin.val_zero]
      split_ifs <;> omega
    · rw [fuseIndex_row'_val, Fin.val_last]
      simp only [axisSideRow]
      split_ifs <;> omega
  ext p
  simp only [axisOuterCells, Set.mem_insert_iff, Set.mem_image]
  constructor
  · rintro ⟨⟨a, i⟩, hz, rfl⟩
    have hz' : i = (axisDiagram w hnm r e).X a ∨ i = (axisDiagram w hnm r e).O a := by
      simpa [Diagram.markCells, eq_comm] using hz
    obtain ⟨j | u, rfl⟩ := (axisColEquiv w hnm).surjective a
    · right
      rw [show (axisColEquiv w hnm) (Sum.inl j) = axisCol w (n := n) j from rfl] at hz' ⊢
      rw [axisDiagram_X, axisDiagram_O] at hz'
      rcases hz' with rfl | rfl
      · exact ⟨(j, (diagram w r).X j), by simp [Diagram.markCells], (hold j _).symm⟩
      · exact ⟨(j, (diagram w r).O j), by simp [Diagram.markCells], (hold j _).symm⟩
    · left
      rw [show (axisColEquiv w hnm) (Sum.inr u) = axisSideCol w hnm u from rfl] at hz' ⊢
      rw [axisDiagram_X_side, axisDiagram_O_side] at hz'
      rcases hz' with rfl | rfl <;> exact hside u _
  · rintro (rfl | ⟨⟨j, i⟩, hz, rfl⟩)
    · exact ⟨(axisSideCol w hnm false, (axisDiagram w hnm r e).X (axisSideCol w hnm false)),
        by simp [Diagram.markCells], by rw [axisDiagram_X_side]; exact hside _ _⟩
    · refine ⟨(axisCol w (n := n) j, axisRow w (n := n) i), ?_, hold j i⟩
      have hz' : i = (diagram w r).X j ∨ i = (diagram w r).O j := by
        simpa [Diagram.markCells, eq_comm] using hz
      rcases hz' with rfl | rfl
      · simp [Diagram.markCells, axisDiagram_X]
      · simp [Diagram.markCells, axisDiagram_O]

end BraidGrid

end Grid
