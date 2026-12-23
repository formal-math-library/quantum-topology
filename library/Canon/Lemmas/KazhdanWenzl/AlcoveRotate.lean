/-
The rotation of alcove diagrams by the row of full width.
-/
import Canon.Lemmas.KazhdanWenzl.AlcoveTableaux

/-!
# The rotation of alcove diagrams

With `K = l - n`, the rotation of an alcove diagram with rows `μ_0, …, μ_(n-1)` is the alcove
diagram with rows `K + μ_(n-1), μ_0, …, μ_(n-2)`. On the numbers `μ_i - i` modulo `l` it is the
translation by `-1`, so it maps steps to steps, lowering the content by `1` modulo `l`.

## Main results

* `KazhdanWenzl.Alc.rotate`: the rotation.
* `KazhdanWenzl.Alc.rowLen_rotate`: its rows.
* `KazhdanWenzl.Alc.edge_rotate`: it maps steps to steps.
* `KazhdanWenzl.Alc.exists_rotate_iterate_root`: its iterates at the empty diagram are the
  rectangles of width `K`.
-/

namespace YoungDiagram

/-- The diagram with the rows `f i`, `i < n`, of a decreasing function. -/
def ofRowFun (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i j, i ≤ j → f j ≤ f i) : YoungDiagram where
  cells := (Finset.range n ×ˢ Finset.range (f 0)).filter fun c => c.2 < f c.1
  isLowerSet a b h ha := by
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_range,
      Set.mem_ofPred_eq] at ha ⊢
    have h1 := h.1
    have h2 := h.2
    have h3 := hf b.1 a.1 h1
    exact ⟨⟨by omega, by omega⟩, by omega⟩

/-- The rows of `ofRowFun`. -/
theorem rowLen_ofRowFun (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i j, i ≤ j → f j ≤ f i) (i : ℕ) :
    (ofRowFun n f hf).rowLen i = if i < n then f i else 0 := by
  have h : ∀ j, j < (ofRowFun n f hf).rowLen i ↔ j < if i < n then f i else 0 := by
    intro j
    have h0 := hf 0 i (Nat.zero_le _)
    rw [← mem_iff_lt_rowLen, ofRowFun, ← mem_cells]
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    split_ifs <;> omega
  exact le_antisymm (le_of_not_gt fun h1 => lt_irrefl _ ((h _).1 h1))
    (le_of_not_gt fun h1 => lt_irrefl _ ((h _).2 h1))

/-- `ofRowFun` has at most `n` rows. -/
theorem colLen_ofRowFun_le (n : ℕ) (f : ℕ → ℕ) (hf : ∀ i j, i ≤ j → f j ≤ f i) :
    (ofRowFun n f hf).colLen 0 ≤ n := by
  by_contra h
  have h1 : (n, 0) ∈ ofRowFun n f hf := mem_iff_lt_colLen.2 (not_le.1 h)
  rw [mem_iff_lt_rowLen, rowLen_ofRowFun, if_neg (lt_irrefl n)] at h1
  omega

/-- Diagrams with the same rows are equal. -/
theorem eq_of_forall_rowLen {μ ν : YoungDiagram} (h : ∀ i, μ.rowLen i = ν.rowLen i) : μ = ν :=
  YoungDiagram.ext (Finset.ext fun c => by
    rw [mem_cells, mem_cells, mem_iff_lt_rowLen, mem_iff_lt_rowLen, h])

/-- A diagram whose rows are at most those of another lies in it. -/
theorem le_of_forall_rowLen {μ ν : YoungDiagram} (h : ∀ i, μ.rowLen i ≤ ν.rowLen i) : μ ≤ ν :=
  fun c hc => mem_iff_lt_rowLen.2 (lt_of_lt_of_le (mem_iff_lt_rowLen.1 hc) (h c.1))

end YoungDiagram

namespace KazhdanWenzl.Alc

open YoungDiagram

variable {n l m : ℕ}

/-- The rows of the rotation of `μ`. -/
def rotateFun (μ : Alc n l m) (i : ℕ) : ℕ :=
  if i = 0 then l - n + μ.1.1.rowLen (n - 1) else μ.1.1.rowLen (i - 1)

theorem rotateFun_anti (μ : Alc n l m) : ∀ i j, i ≤ j → μ.rotateFun j ≤ μ.rotateFun i := by
  intro i j hij
  simp only [rotateFun]
  rcases Nat.eq_zero_or_pos j with hj | hj
  · rw [if_pos hj, if_pos (by omega)]
  rw [if_neg (by omega)]
  have h0 := μ.1.1.rowLen_anti 0 (j - 1) (Nat.zero_le _)
  have h1 : μ.1.1.rowLen 0 ≤ μ.1.1.rowLen (n - 1) + (l - n) := μ.2
  split_ifs with hi
  · omega
  · exact μ.1.1.rowLen_anti (i - 1) (j - 1) (by omega)

/-- The rotation has `l - n` cells more. -/
theorem card_rotate (μ : Alc n l m) (hn : 1 ≤ n) :
    (YoungDiagram.ofRowFun n μ.rotateFun μ.rotateFun_anti).card = l - n + m := by
  obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
  rw [← sum_rowLen (colLen_ofRowFun_le _ _ _), Finset.sum_range_succ']
  simp only [rowLen_ofRowFun, rotateFun]
  have h := sum_rowLen (μ := μ.1.1) μ.1.2.2
  rw [μ.1.2.1, Finset.sum_range_succ] at h
  rw [Finset.sum_congr rfl (g := fun i => μ.1.1.rowLen i) fun i hi => ?_]
  · rw [if_pos (by omega), if_pos trivial]
    simp only [Nat.add_sub_cancel] at *
    omega
  · rw [if_pos (by simpa using hi), if_neg (Nat.succ_ne_zero i)]
    exact congrArg μ.1.1.rowLen (Nat.add_sub_cancel i 1)

/-- **The rotation of an alcove diagram.** -/
def rotate (hn : 2 ≤ n) (μ : Alc n l m) : Alc n l (l - n + m) :=
  ofIsAlcove (μ := YoungDiagram.ofRowFun n μ.rotateFun μ.rotateFun_anti)
    ⟨colLen_ofRowFun_le _ _ _, by
      simp only [rowLen_ofRowFun, rotateFun]
      rw [if_pos (by omega), if_pos trivial, if_pos (by omega), if_neg (by omega)]
      have h := μ.1.1.rowLen_anti (n - 1 - 1) (n - 1) (by omega)
      omega⟩
    (card_rotate μ (by omega))

/-- The rows of the rotation. -/
theorem rowLen_rotate (hn : 2 ≤ n) (μ : Alc n l m) (i : ℕ) :
    (rotate hn μ).1.1.rowLen i =
      if i < n then (if i = 0 then l - n + μ.1.1.rowLen (n - 1) else μ.1.1.rowLen (i - 1))
      else 0 := by
  exact rowLen_ofRowFun n μ.rotateFun μ.rotateFun_anti i

/-- **The rotation maps steps to steps.**  A step in row `r` becomes a step in row `r + 1`
modulo `n`, and its content falls by `1` modulo `l`. -/
theorem edge_rotate (hn : 2 ≤ n) {μ : Alc n l m} {ν : Alc n l (m + 1)}
    {r : ℕ} (hr : r < n)
    (hrow : ∀ i, ν.1.1.rowLen i = if i = r then μ.1.1.rowLen i + 1 else μ.1.1.rowLen i) :
    edge n l (l - n + m) (rotate hn μ) (rotate hn ν) ∧
      ∀ i, (rotate hn ν).1.1.rowLen i =
        if i = (if r = n - 1 then 0 else r + 1) then (rotate hn μ).1.1.rowLen i + 1
        else (rotate hn μ).1.1.rowLen i := by
  have key : ∀ i, (rotate hn ν).1.1.rowLen i =
      if i = (if r = n - 1 then 0 else r + 1) then (rotate hn μ).1.1.rowLen i + 1
      else (rotate hn μ).1.1.rowLen i := by
    intro i
    rw [rowLen_rotate, rowLen_rotate]
    simp only [hrow]
    split_ifs <;> omega
  refine ⟨le_of_forall_rowLen fun i => ?_, key⟩
  rw [key i]
  split_ifs <;> omega

/-- The iterates of the rotation at the empty diagram are the rectangles of width `l - n`. -/
theorem exists_rotate_iterate_root (hn : 2 ≤ n) (μ : Alc n l 0) (j : ℕ) (hj : j ≤ n) :
    ∃ κ : Alc n l (j * (l - n)),
      ∀ i, κ.1.1.rowLen i = if i < j then l - n else 0 := by
  induction j with
  | zero =>
    refine ⟨⟨⟨μ.1.1, μ.1.2.1.trans (Nat.zero_mul _).symm, μ.1.2.2⟩, μ.2⟩, fun i => ?_⟩
    rw [if_neg (Nat.not_lt_zero i)]
    by_contra h
    have h2 : μ.1.1 = ⊥ := eq_bot_of_card_eq_zero μ.1.2.1
    exact notMem_bot _ (h2 ▸ mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero h))
  | succ j ih =>
    obtain ⟨κ, hκ⟩ := ih (by omega)
    have e : l - n + j * (l - n) = (j + 1) * (l - n) := by ring
    refine ⟨⟨⟨(rotate hn κ).1.1, (rotate hn κ).1.2.1.trans e, (rotate hn κ).1.2.2⟩,
      (rotate hn κ).2⟩, fun i => ?_⟩
    change (rotate hn κ).1.1.rowLen i = _
    rw [rowLen_rotate, hκ, hκ]
    split_ifs <;> omega

end KazhdanWenzl.Alc
