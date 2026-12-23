/-
The braid of the designed grid with the axis of the first positions.
-/
import Canon.Lemmas.Dowlin.DesignedPresents
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.Word
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.AxisGrid
import Canon.Lemmas.Braid.Torus

/-!
# The braid of the designed grid with the axis

Let `G` be the designed grid of a word `w` on `m` strands with the rectangle of the axis of the
positions below `n`, every block showing its crossing and the axis in the direction `true`.  Its
braid has one more strand.  Turned around the cylinder, the left column of the rectangle brings
that strand down over the first `n` closing arcs, each of these arcs then passes over it in the
half twist on the left, and nothing else changes.  By the identities of half twists the braid of
`G` is conjugate to that of `axisWord w n`.

## Main results

* `FloerLinks.GrigsbyNi.braidStrands_axisDiagram`: there are `m + 1` strands.
* `FloerLinks.GrigsbyNi.braidLetters_axisDiagram`: the crossings of the grid.
* `FloerLinks.GrigsbyNi.markovEquiv_axisDiagram`: the braid is that of `axisWord w n`, up to
  conjugation.
-/

namespace FloerLinks.GrigsbyNi

open Grid Grid.BraidGrid Garside Braid

/-! ### Products of letters -/

/-- The value of a letter with a numbered position; positions out of range give `1`. -/
def letterVal (N : ℕ) (l : ℕ × Bool) : BraidGroup N :=
  if l.2 then BraidGroup.σNat N l.1 else (BraidGroup.σNat N l.1)⁻¹

/-- The value of a word of crossings is the product of the values of its letters. -/
theorem mk_finWord (N : ℕ) (L : List (ℕ × Bool)) :
    BraidGroup.mk N (FreeGroup.mk (finWord N L)) = (L.map (letterVal N)).prod := by
  induction L with
  | nil => simp [finWord, ← FreeGroup.one_eq_mk]
  | cons a L ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    obtain ⟨i, b⟩ := a
    by_cases h : i < N - 1
    · rw [show finWord N ((i, b) :: L) = [((⟨i, h⟩ : Fin (N - 1)), b)] ++ finWord N L by
        simp [finWord, h], ← FreeGroup.mul_mk, map_mul]
      congr 1
      cases b
      · rw [show [((⟨i, h⟩ : Fin (N - 1)), false)] = FreeGroup.invRev
            [((⟨i, h⟩ : Fin (N - 1)), true)]
          by rfl, ← FreeGroup.inv_mk, map_inv]
        simp [letterVal, BraidGroup.σNat_of_lt h, BraidGroup.σ]
        rfl
      · simp [letterVal, BraidGroup.σNat_of_lt h, BraidGroup.σ]
        rfl
    · rw [show finWord N ((i, b) :: L) = finWord N L by simp [finWord, h]]
      simp [letterVal, BraidGroup.σNat_of_le (not_lt.1 h)]

variable {M : Type*} [Group M]

/-- The product over a concatenation is the product of the products. -/
theorem prod_map_flatMap {α β : Type*} (f : β → M) (g : α → List β) (L : List α) :
    ((L.flatMap g).map f).prod = (L.map fun a => ((g a).map f).prod).prod := by
  induction L <;> simp [*]

/-- A descending run from `k` of `j` terms. -/
theorem prod_range_sub_eq_descFrom (s : ℕ → M) (k j : ℕ) :
    ((List.range j).map fun a => s (k - a)).prod = descFrom s k j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.range_succ, descFrom_succ, ih]

/-- A descending run down to `k` of `j` terms. -/
theorem prod_range_desc_eq_descProd (s : ℕ → M) (k j : ℕ) :
    ((List.range j).map fun a => s (k + j - 1 - a)).prod = descProd (fun i => s (i + k)) j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, descProd_succ, ← ih]
    congr 1
    · congr 1; omega
    · refine congrArg List.prod (List.map_congr_left fun a _ => ?_)
      simp only [Function.comp_apply]
      congr 1; omega

/-- An ascending run of inverses from `k` of `j` terms. -/
theorem prod_range_inv_eq (s : ℕ → M) (k j : ℕ) :
    ((List.range j).map fun a => (s (k + a))⁻¹).prod = (descProd (fun i => s (i + k)) j)⁻¹ := by
  induction j with
  | zero => simp [descProd]
  | succ j ih => simp [List.range_succ, descProd_succ, ih, add_comm]

/-- The half twist in descending blocks, cut at `n`. -/
theorem halfTwistDesc_split (s : ℕ → M) {n r : ℕ} (h : n ≤ r) :
    halfTwistDesc s r = ((List.range n).map fun k => descProd (fun i => s (i + k)) (r - k)).prod *
      halfTwistDesc (fun i => s (i + n)) (r - n) := by
  rw [halfTwistDesc_eq_prod, halfTwistDesc_eq_prod,
    show List.range r = List.range n ++ (List.range (r - n)).map (n + ·) by
      rw [← List.range_add, Nat.add_sub_cancel' h],
    List.map_append, List.prod_append, List.map_map]
  refine congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun a _ => ?_))
  simp only [Function.comp_apply]
  rw [show r - (n + a) = r - n - a by omega]
  simp only [add_assoc, Nat.add_comm n a]

/-- A half twist in which the first `n` descending blocks are longer by one. -/
theorem prod_long_blocks (s : ℕ → M) {m n : ℕ} (h : ArtinFamily s m) (hnm : n ≤ m) :
    descFrom s (m - 1) n *
        (((List.range n).map fun k => descProd (fun i => s (i + k)) (m - k)).prod *
          halfTwistDesc (fun i => s (i + n)) (m - n - 1)) =
      halfTwist s m * (ascProd s n * (descProd (fun i => s (i + n)) (m - n))⁻¹) := by
  have hs : ArtinFamily (fun i => s (i + n)) (m - n) :=
    ⟨fun i j hij hj => h.comm _ _ (by omega) (by omega), fun i hi => by
      simpa [add_right_comm] using h.braid (i + n) (by omega)⟩
  have hT : halfTwist s m =
      ((List.range n).map fun k => descProd (fun i => s (i + k)) (m - k)).prod *
      halfTwistDesc (fun i => s (i + n)) (m - n) := by
    rw [← halfTwistDesc_split s hnm, h.halfTwistDesc_eq le_rfl]
  have hQ : halfTwistDesc (fun i => s (i + n)) (m - n - 1) =
      halfTwistDesc (fun i => s (i + n)) (m - n) * (descProd (fun i => s (i + n)) (m - n))⁻¹ := by
    rcases Nat.eq_zero_or_pos (m - n) with h0 | h0
    · simp [h0, halfTwistDesc, descProd]
    · rw [hs.halfTwistDesc_eq (by omega), hs.halfTwistDesc_eq le_rfl]
      conv_rhs => rw [show m - n = m - n - 1 + 1 by omega]
      rw [hs.halfTwist_succ_eq_mul_descProd (by omega), mul_inv_cancel_right]
  rw [hQ, ← mul_assoc ((List.range n).map _).prod, ← hT, ← mul_assoc,
    ← h.halfTwist_mul_ascProd_le hnm le_rfl, mul_assoc]

/-! ### The rows met before a column -/

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hnm : n ≤ m)

/-- The order of the old rows is kept. -/
theorem axisRow_strictMono : StrictMono (axisRow w (n := n)) := fun i j h => by
  rw [Fin.lt_def] at h ⊢
  simp only [axisRow]
  split_ifs <;> omega

variable {e : Bool}

/-- The column of the `O` of an old row. -/
theorem axisDiagram_O_symm (j : Fin (size w)) :
    (axisDiagram w hnm (crossings w) e).O.symm (axisRow w (n := n) j) =
      axisCol w (n := n) ((diagram w (crossings w)).O.symm j) :=
  (Equiv.symm_apply_eq _).2 (by rw [axisDiagram_O, Equiv.apply_symm_apply])

/-- The column of the `X` of an old row. -/
theorem axisDiagram_X_symm (j : Fin (size w)) :
    (axisDiagram w hnm (crossings w) e).X.symm (axisRow w (n := n) j) =
      axisCol w (n := n) ((diagram w (crossings w)).X.symm j) :=
  (Equiv.symm_apply_eq _).2 (by rw [axisDiagram_X, Equiv.apply_symm_apply])

/-- The column of the `O` of a row of the rectangle. -/
theorem axisDiagram_O_symm_side (u : Bool) :
    (axisDiagram w hnm (crossings w) e).O.symm (axisSideRow w (n := n) u) =
      axisSideCol w hnm (!e ^^ u) :=
  (Equiv.symm_apply_eq _).2 (by rw [axisDiagram_O_side]; cases e <;> simp)

/-- The column of the `X` of a row of the rectangle. -/
theorem axisDiagram_X_symm_side (u : Bool) :
    (axisDiagram w hnm (crossings w) e).X.symm (axisSideRow w (n := n) u) =
      axisSideCol w hnm (e ^^ u) :=
  (Equiv.symm_apply_eq _).2 (by rw [axisDiagram_X_side]; cases e <;> simp)

/-- The rows met before `c`: the old rows met before the corresponding column, and one row of
the rectangle. -/
theorem rowsBefore_axisDiagram (c c' : ℕ)
    (h : ∀ i : Fin (size w), (axisCol w (n := n) i : ℕ) < c ↔ (i : ℕ) < c') :
    (axisDiagram w hnm (crossings w) e).rowsBefore c =
      insert (axisSideRow w (n := n) (!e ^^ decide (c = 0 ∨ n + 1 < c)))
        (((diagram w (crossings w)).rowsBefore c').map
          ⟨_, (axisRow_strictMono w (n := n)).injective⟩) := by
  have h' : ∀ i : Fin (size w), c ≤ (axisCol w (n := n) i : ℕ) ↔ c' ≤ (i : ℕ) := fun i => by
    have := h i; omega
  have hm : ∀ i j : Fin (size w),
      axisCol w (n := n) i < axisCol w (n := n) j ↔ i < j := fun i j => by
    simp only [Fin.lt_def, axisCol]; split_ifs <;> omega
  ext x
  obtain ⟨j | u, rfl⟩ := (bijective_axisRow w (n := n)).2 x
  · have hne : ∀ u, axisRow w (n := n) j ≠ axisSideRow w (n := n) u := fun u e => by
      simpa using (bijective_axisRow w (n := n)).1 (a₁ := Sum.inl j) (a₂ := Sum.inr u) e
    simp [Diagram.rowsBefore, axisDiagram_O_symm, axisDiagram_X_symm, h, h', hm, hne]
  · have hne : ∀ i, axisRow w (n := n) i ≠ axisSideRow w (n := n) u := fun i e => by
      simpa using (bijective_axisRow w (n := n)).1 (a₁ := Sum.inl i) (a₂ := Sum.inr u) e
    have hu : ∀ v, axisSideRow w (n := n) u = axisSideRow w (n := n) v ↔ u = v := fun v =>
      ⟨fun e => Sum.inr.inj
        ((bijective_axisRow w (n := n)).1 (a₁ := Sum.inr u) (a₂ := Sum.inr v) e), congrArg _⟩
    simp only [Diagram.rowsBefore, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and,
      axisDiagram_O_symm_side, axisDiagram_X_symm_side, Finset.mem_insert, Finset.mem_map,
      Function.Embedding.coeFn_mk, hne, and_false, exists_false, or_false, hu]
    cases e <;> cases u <;> simp [axisSideCol] <;> omega

/-- The rows met before a column that satisfy a condition, counted in the designed grid. -/
theorem card_filter_rowsBefore_axisDiagram (c c' : ℕ)
    (h : ∀ i : Fin (size w), (axisCol w (n := n) i : ℕ) < c ↔ (i : ℕ) < c')
    (p : Fin (size w + 2) → Prop) [DecidablePred p] :
    (((axisDiagram w hnm (crossings w) e).rowsBefore c).filter p).card =
      (((diagram w (crossings w)).rowsBefore c').filter fun i => p (axisRow w (n := n) i)).card +
        if p (axisSideRow w (n := n) (!e ^^ decide (c = 0 ∨ n + 1 < c))) then 1 else 0 := by
  have hne : axisSideRow w (n := n) (!e ^^ decide (c = 0 ∨ n + 1 < c)) ∉
      ((diagram w (crossings w)).rowsBefore c').map
        ⟨_, (axisRow_strictMono w (n := n)).injective⟩ := by
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
    intro i _ e
    simpa using (bijective_axisRow w (n := n)).1 (a₁ := Sum.inl i) (a₂ := Sum.inr _) e
  rw [rowsBefore_axisDiagram w hnm c c' h, Finset.filter_insert, Finset.filter_map]
  split_ifs with hp
  · rw [Finset.card_insert_of_notMem (fun hh => hne ?_), Finset.card_map]
    · rfl
    · simp only [Finset.mem_map, Finset.mem_filter] at hh ⊢
      obtain ⟨a, ⟨ha, -⟩, e⟩ := hh
      exact ⟨a, ha, e⟩
  · rw [Finset.card_map]; rfl

/-- The rows met before the first column of the designed grid are the closing arcs. -/
theorem rowsBefore_zero :
    (diagram w (crossings w)).rowsBefore 0 =
      Finset.univ.image fun k => rowIdx w (.top k) := by
  refine (Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
    have hO : (diagram w (crossings w)).O.symm (rowIdx w (.top k)) = colIdx w (.right k) := by
      rw [Equiv.symm_apply_eq, diagram_O]; rfl
    have hX : (diagram w (crossings w)).X.symm (rowIdx w (.top k)) = colIdx w (.left k) := by
      rw [Equiv.symm_apply_eq, diagram_X]; rfl
    have hlt : colIdx w (.left k) < colIdx w (.right k) := (colIdx w).lt_iff_lt.2
      ((col_lt w (colKey_left w k) (colKey_right w k)).2 (Or.inl (by omega)))
    simp only [Diagram.rowsBefore, hO, hX, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact Or.inr ⟨hlt, Or.inr (Nat.zero_le _)⟩
  · rw [Finset.card_image_of_injective _ fun a b e => Row.top.inj ((rowIdx w).injective e),
      Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (braidStrands_diagram w)

/-- The braid of the grid with the axis has one strand more than the word. -/
theorem braidStrands_axisDiagram :
    (axisDiagram w hnm (crossings w) e).braidStrands = m + 1 := by
  rw [Diagram.braidStrands, ← Finset.filter_true (s := Diagram.rowsBefore _ 0),
    card_filter_rowsBefore_axisDiagram w hnm 0 0 (by simp), Finset.filter_true,
    if_pos trivial]
  exact congrArg (· + 1) (braidStrands_diagram w)

/-! ### The crossings -/

include hnm in
/-- A row from `size w - n` on is the closing arc of a position below `n`. -/
theorem exists_top_of_le {i : Fin (size w)} (h : size w - n ≤ (i : ℕ)) :
    ∃ k : Fin m, (k : ℕ) < n ∧ i = rowIdx w (.top k) := by
  have := i.isLt
  refine ⟨⟨size w - 1 - i, by omega⟩, by simp only; omega, Fin.ext ?_⟩
  rw [rowIdx_top_val]; simp only; omega

/-- The left column of the rectangle. -/
theorem columnLetters_sideLeft :
    (axisDiagram w hnm (crossings w) true).columnLetters (axisSideCol w hnm false) =
      (List.range n).map fun a => (m - 1 - a, true) := by
  have hcut := cut_le_size w hnm
  have hX : (axisDiagram w hnm (crossings w) true).X (axisSideCol w hnm false) =
      axisSideRow w (n := n) true := by rw [axisDiagram_X_side]; rfl
  have hO : (axisDiagram w hnm (crossings w) true).O (axisSideCol w hnm false) =
      axisSideRow w (n := n) false := by rw [axisDiagram_O_side]; rfl
  have hc : (axisSideCol w hnm false : ℕ) = 0 := by simp [axisSideCol]
  rw [Diagram.columnLetters, hX, hO, if_neg (by simp [axisSideRow, Fin.lt_def]; omega), hc,
    card_filter_rowsBefore_axisDiagram w hnm 0 0 (by simp),
    card_filter_rowsBefore_axisDiagram w hnm 0 0 (by simp), rowsBefore_zero]
  have e1 : (Finset.univ.filter fun k : Fin m =>
      axisSideRow w (n := n) false < axisRow w (n := n) (rowIdx w (.top k)) ∧
        axisRow w (n := n) (rowIdx w (.top k)) < axisSideRow w (n := n) true).card = n := by
    have he : (Finset.univ.filter fun k : Fin m => (k : ℕ) < n).card = n := by
      rw [← Finset.card_map Fin.valEmbedding,
        show (Finset.univ.filter fun k : Fin m => (k : ℕ) < n).map Fin.valEmbedding =
          Finset.range n by
        ext a
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range,
          Fin.valEmbedding_apply]
        exact ⟨fun ⟨k, hk, e⟩ => e ▸ hk, fun ha => ⟨⟨a, by omega⟩, ha, rfl⟩⟩, Finset.card_range]
    refine Eq.trans (congrArg Finset.card (Finset.filter_congr fun k _ => ?_)) he
    have := k.isLt
    have := le_size w
    simp only [Fin.lt_def, axisSideRow, axisRow, rowIdx_top_val, Bool.false_eq_true, if_false,
      if_true]
    split_ifs <;> omega
  have e2 : (Finset.univ.filter fun k : Fin m =>
      axisRow w (n := n) (rowIdx w (.top k)) < axisSideRow w (n := n) true).card = m := by
    rw [Finset.filter_true_of_mem fun k _ => ?_, Finset.card_univ, Fintype.card_fin]
    have := (rowIdx w (.top k)).isLt
    simp only [Fin.lt_def, axisSideRow, axisRow, if_true]
    split_ifs <;> omega
  simp only [Finset.filter_image, Finset.card_image_of_injective _ (fun a b e =>
      Row.top.inj ((rowIdx w).injective e) : Function.Injective fun k : Fin m => rowIdx w (.top k)),
    e1, e2, true_or, decide_true, Bool.not_true, Bool.false_xor, lt_self_iff_false, and_false,
    if_false, add_zero]

/-- The right column of the rectangle crosses nothing. -/
theorem columnLetters_sideRight :
    (axisDiagram w hnm (crossings w) e).columnLetters (axisSideCol w hnm true) = [] := by
  have hcut := cut_le_size w hnm
  have hX : (axisDiagram w hnm (crossings w) e).X (axisSideCol w hnm true) =
      axisSideRow w (n := n) (!e) := by rw [axisDiagram_X_side]; cases e <;> rfl
  have hO : (axisDiagram w hnm (crossings w) e).O (axisSideCol w hnm true) =
      axisSideRow w (n := n) e := by rw [axisDiagram_O_side]; cases e <;> rfl
  have hc : (axisSideCol w hnm true : ℕ) = n + 1 := by simp [axisSideCol]
  have h : ∀ i : Fin (size w), (axisCol w (n := n) i : ℕ) < n + 1 ↔ (i : ℕ) < n := fun i => by
    simp only [axisCol]; split_ifs <;> omega
  have hz : (((axisDiagram w hnm (crossings w) e).rowsBefore (n + 1)).filter fun j =>
      axisSideRow w (n := n) false < j ∧ j < axisSideRow w (n := n) true).card = 0 := by
    rw [card_filter_rowsBefore_axisDiagram w hnm _ n h,
      if_neg (by cases e <;> simp [axisSideRow, Fin.lt_def]),
      Finset.filter_eq_empty_iff.2 fun i hi hp => ?_]
    · simp
    have hle : size w - n ≤ (i : ℕ) := by
      have := hp.1
      simp only [Fin.lt_def, axisSideRow, axisRow, Bool.false_eq_true, if_false] at this
      split_ifs at this <;> omega
    obtain ⟨k, hk, rfl⟩ := exists_top_of_le w hnm hle
    have hX' : (diagram w (crossings w)).X.symm (rowIdx w (.top k)) = colIdx w (.left k) := by
      rw [Equiv.symm_apply_eq, diagram_X]; rfl
    have hO' : (diagram w (crossings w)).O.symm (rowIdx w (.top k)) = colIdx w (.right k) := by
      rw [Equiv.symm_apply_eq, diagram_O]; rfl
    have hr : ¬ (colIdx w (.right k) : ℕ) < n := fun hr => by
      have he : colIdx w (.left ⟨(colIdx w (.right k) : ℕ), by omega⟩) = colIdx w (.right k) :=
        Fin.ext (colIdx_left_val w ⟨(colIdx w (.right k) : ℕ), by omega⟩)
      simpa using (colIdx w).injective he
    have hlt : (colIdx w (.left k) : ℕ) < n := by rw [colIdx_left_val]; exact hk
    simp only [Diagram.rowsBefore, Finset.mem_filter, hX', hO'] at hi
    omega
  have hrow : axisSideRow w (n := n) false < axisSideRow w (n := n) true := by
    simp [axisSideRow, Fin.lt_def]
  rw [Diagram.columnLetters, hX, hO, hc]
  cases e <;> simp only [Bool.not_true, Bool.not_false, if_pos hrow, if_neg hrow.not_gt, hz,
    List.range_zero, List.map_nil]

/-- A column keeps its crossings unless one of its rows is above the row of the rectangle met
there. -/
theorem columnLetters_axisCol_same {j : Fin (size w)}
    (hX : ¬ axisSideRow w (n := n) (!e ^^ decide ((axisCol w (n := n) j : ℕ) = 0 ∨
      n + 1 < (axisCol w (n := n) j : ℕ))) < axisRow w (n := n) ((diagram w (crossings w)).X j))
    (hO : ¬ axisSideRow w (n := n) (!e ^^ decide ((axisCol w (n := n) j : ℕ) = 0 ∨
      n + 1 < (axisCol w (n := n) j : ℕ))) < axisRow w (n := n) ((diagram w (crossings w)).O j)) :
    (axisDiagram w hnm (crossings w) e).columnLetters (axisCol w (n := n) j) =
      (diagram w (crossings w)).columnLetters j := by
  have h : ∀ i : Fin (size w), (axisCol w (n := n) i : ℕ) < (axisCol w (n := n) j : ℕ) ↔
      (i : ℕ) < j := fun i => by simp only [axisCol]; split_ifs <;> omega
  simp only [Diagram.columnLetters, axisDiagram_X, axisDiagram_O,
    (axisRow_strictMono w (n := n)).lt_iff_lt,
    card_filter_rowsBefore_axisDiagram w hnm _ _ h, hX, hO, and_false, if_false, add_zero]

/-- No old row is above the upper row of the rectangle. -/
theorem not_sideCheck_true_lt (i : Fin (size w)) :
    ¬ axisSideRow w (n := n) true < axisRow w (n := n) i := by
  have := i.isLt
  simp only [Fin.lt_def, axisSideRow, axisRow, if_true]; split_ifs <;> omega

/-- A column after the rectangle keeps its crossings. -/
theorem columnLetters_axisCol_of_le {j : Fin (size w)} (hj : n ≤ (j : ℕ)) :
    (axisDiagram w hnm (crossings w) true).columnLetters (axisCol w (n := n) j) =
      (diagram w (crossings w)).columnLetters j := by
  have hd : decide ((axisCol w (n := n) j : ℕ) = 0 ∨ n + 1 < (axisCol w (n := n) j : ℕ)) = true :=
    decide_eq_true (by simp only [axisCol]; split_ifs <;> omega)
  refine columnLetters_axisCol_same w hnm ?_ ?_ <;> rw [hd] <;> exact not_sideCheck_true_lt w _

/-- Each of the first `n` closing arcs also comes down over the lower row of the rectangle. -/
theorem columnLetters_axisCol_left {k : Fin m} (hk : (k : ℕ) < n) :
    (axisDiagram w hnm (crossings w) true).columnLetters
        (axisCol w (n := n) (colIdx w (.left k))) =
      (List.range (m - k)).map fun a => (m - 1 - a, true) := by
  have hkm := k.isLt
  have hcut := cut_le_size w hnm
  set j := colIdx w (.left k) with hj
  have hjv : (j : ℕ) = k := colIdx_left_val w k
  have h : ∀ i : Fin (size w), (axisCol w (n := n) i : ℕ) < (axisCol w (n := n) j : ℕ) ↔
      (i : ℕ) < j := fun i => by simp only [axisCol]; split_ifs <;> omega
  have hd : decide ((axisCol w (n := n) j : ℕ) = 0 ∨ n + 1 < (axisCol w (n := n) j : ℕ)) = false :=
    decide_eq_false fun hh => by
      simp only [axisCol] at hh; split_ifs at hh <;> rcases hh with h0 | h0 <;> omega
  have hX : (diagram w (crossings w)).X j = rowIdx w (.top k) := by rw [hj, diagram_X]; rfl
  have hO : (diagram w (crossings w)).O j = rowIdx w (.strand k 0) := by rw [hj, diagram_O]; rfl
  have hOlow : (rowIdx w (.strand k 0) : ℕ) < size w - n := by
    refine Nat.lt_of_not_le fun hle => ?_
    obtain ⟨k', -, e⟩ := exists_top_of_le w hnm hle
    simpa using (rowIdx w).injective e
  have hXO : ¬ rowIdx w (.top k) < rowIdx w (.strand k 0) := by
    rw [Fin.lt_def, rowIdx_top_val]; omega
  have hs1 : axisSideRow w (n := n) false < axisRow w (n := n) (rowIdx w (.top k)) := by
    simp only [Fin.lt_def, axisSideRow, axisRow, rowIdx_top_val, Bool.false_eq_true, if_false]
    split_ifs <;> omega
  have hs2 : axisRow w (n := n) (rowIdx w (.strand k 0)) < axisSideRow w (n := n) false := by
    simp only [Fin.lt_def, axisSideRow, axisRow, Bool.false_eq_true, if_false]
    split_ifs ; omega
  have hb : (((diagram w (crossings w)).rowsBefore j).filter fun i =>
      (diagram w (crossings w)).O j < i ∧ i < (diagram w (crossings w)).X j).card = m - 1 - k := by
    have := congrArg List.length (columnLetters_left w k)
    rw [← hj, Diagram.columnLetters, hX, hO, if_neg hXO] at this
    rw [hX, hO]
    simpa using this
  have hp : (((diagram w (crossings w)).rowsBefore j).filter fun i =>
      i < (diagram w (crossings w)).X j).card = m - 1 := by
    rw [hX, hj, card_rowsBefore]
    simp only [(rowIdx w).lt_iff_lt]
    rw [card_filter_eq_card_map w (fun k' => if k' < k then Row.strand k' 0 else Row.top k')
      (fun a b hab => ?_) (Finset.univ.erase k) fun x => ?_]
    · simp
    · by_cases ha : a < k <;> by_cases hb : b < k <;> simp_all
    · rw [alive_left_iff]
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨⟨k', hkk', rfl⟩ | ⟨k', hkk', rfl⟩, h⟩
        · exact ⟨k', fun e => by subst e; exact lt_irrefl _ h, by simp [not_lt.2 hkk']⟩
        · exact ⟨k', hkk'.ne, by simp [hkk']⟩
      · rintro ⟨k', hne, rfl⟩
        have hk' := k'.isLt
        by_cases h : k' < k
        · rw [if_pos h, row_lt w (rowKey_strand w k' 0) (rowKey_top w k)]
          exact ⟨Or.inr ⟨k', h, rfl⟩, by omega⟩
        · rw [if_neg h, row_lt w (rowKey_top w k') (rowKey_top w k)]
          exact ⟨Or.inl ⟨k', not_lt.1 h, rfl⟩, by
            rw [Fin.lt_def] at h; rw [← Fin.val_ne_iff] at hne; omega⟩
  rw [hX] at hb hp
  rw [hO] at hb
  simp only [Diagram.columnLetters, axisDiagram_X, axisDiagram_O, hX, hO,
    (axisRow_strictMono w (n := n)).lt_iff_lt, card_filter_rowsBefore_axisDiagram w hnm _ _ h,
    hd, Bool.not_true, Bool.false_xor, if_neg hXO, hs1, hs2, and_self, if_true, hb, hp,
    show m - 1 - (k : ℕ) + 1 = m - k by omega,
    show m - 1 + 1 - 1 = m - 1 by omega]

/-- The columns of the grid with the axis from left to right. -/
theorem finRange_axisCols :
    List.finRange (size w + 2) =
      axisSideCol w hnm false :: ((List.finRange (size w)).take n).map (axisCol w (n := n)) ++
        axisSideCol w hnm true :: ((List.finRange (size w)).drop n).map (axisCol w (n := n)) := by
  have hcut := cut_le_size w hnm
  refine List.Pairwise.eq_of_mem_iff (r := (· < ·)) (List.pairwise_lt_finRange _) ?_ fun a => ?_
  · have hmem : ∀ x ∈ (List.finRange (size w)).take n, (x : ℕ) < n := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      simp at hi ⊢; omega
    have hmem' : ∀ x ∈ (List.finRange (size w)).drop n, n ≤ (x : ℕ) := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
      simp
    simp only [List.pairwise_append, List.pairwise_cons, List.pairwise_map, List.mem_cons,
      List.mem_map, List.cons_append]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_append, List.mem_map, List.mem_cons] at hx
      rcases hx with ⟨i, -, rfl⟩ | rfl | ⟨i, -, rfl⟩ <;>
        simp only [Fin.lt_def, axisSideCol, axisCol, Bool.false_eq_true, if_false, if_true] <;>
        (try split_ifs) <;> omega
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · refine List.Pairwise.imp ?_ ((List.pairwise_lt_finRange _).take)
      intro i i' h
      simp only [Fin.lt_def, axisCol] at h ⊢; split_ifs <;> omega
    · rintro x ⟨i, hi, rfl⟩
      have := hmem' i hi
      simp only [Fin.lt_def, axisSideCol, axisCol, if_true]; split_ifs <;> omega
    · refine List.Pairwise.imp ?_ ((List.pairwise_lt_finRange _).drop)
      intro i i' h
      simp only [Fin.lt_def, axisCol] at h ⊢; split_ifs <;> omega
    · rintro x ⟨i, hi, rfl⟩ y (rfl | ⟨i', hi', rfl⟩) <;> have := hmem i hi
      · simp only [Fin.lt_def, axisSideCol, axisCol, if_true]; split_ifs; omega
      · have := hmem' i' hi'
        simp only [Fin.lt_def, axisCol]; split_ifs <;> omega
  · obtain ⟨j | u, rfl⟩ := (axisColEquiv w hnm).surjective a
    · have hj : j ∈ (List.finRange (size w)).take n ∨ j ∈ (List.finRange (size w)).drop n := by
        rw [← List.mem_append, List.take_append_drop]; exact List.mem_finRange j
      simp only [List.mem_finRange, true_iff, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map]
      rcases hj with hj | hj
      · exact Or.inr (Or.inl ⟨j, hj, rfl⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨j, hj, rfl⟩))
    · cases u <;> simp [axisColEquiv]

/-- **The crossings of the grid with the axis.** -/
theorem braidLetters_axisDiagram :
    (axisDiagram w hnm (crossings w) true).braidLetters =
      (List.range n).map (fun a => (m - 1 - a, true)) ++
        (List.range n).flatMap (fun k => (List.range (m - k)).map fun a => (m - 1 - a, true)) ++
        (List.range (m - n)).flatMap (fun j =>
          (List.range (m - 1 - (n + j))).map fun a => (m - 1 - 1 - a, true)) ++
        w.map (fun l => (l.1.val, l.2)) ++ untwist m := by
  have hcut := cut_le_size w hnm
  set G := axisDiagram w hnm (crossings w) true with hG
  set D := diagram w (crossings w) with hD
  have hcols := finRange_axisCols w hnm
  have htake : (List.finRange (size w)).take n =
      ((List.finRange m).take n).map fun k => colIdx w (.left k) :=
    List.ext_getElem (by simp; omega) fun i h1 h2 => Fin.ext (by simp [colIdx_left_val])
  have hdrop : ((List.finRange (size w)).drop n).flatMap D.columnLetters =
      (((List.finRange m).drop n).flatMap fun k : Fin m =>
          (List.range (m - 1 - k.val)).map fun a => (m - 1 - 1 - a, true)) ++
        w.map (fun l => (l.1.val, l.2)) ++ untwist m := by
    have := braidLetters_diagram w
    rw [Diagram.braidLetters, ← hD, ← List.take_append_drop n (List.finRange (size w)),
      List.flatMap_append, htake, List.flatMap_map, twist] at this
    conv_rhs at this => rw [← List.take_append_drop n (List.finRange m), List.flatMap_append]
    simp only [hD, columnLetters_left, List.append_assoc] at this ⊢
    exact List.append_cancel_left this
  have hnew : ((List.finRange (size w)).take n).flatMap
      (fun j => G.columnLetters (axisCol w (n := n) j)) =
      (List.range n).flatMap (fun k => (List.range (m - k)).map fun a => (m - 1 - a, true)) := by
    rw [htake, List.flatMap_map, show List.range n = ((List.finRange m).take n).map Fin.val by
      rw [List.map_take, List.map_coe_finRange_eq_range, List.take_range, min_eq_left hnm],
      List.flatMap_map]
    refine List.flatMap_congr fun k hk => columnLetters_axisCol_left w hnm ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
    simp at hi ⊢; omega
  have hold : ((List.finRange (size w)).drop n).flatMap
      (fun j => G.columnLetters (axisCol w (n := n) j)) =
      ((List.finRange (size w)).drop n).flatMap D.columnLetters := by
    refine List.flatMap_congr fun j hj => columnLetters_axisCol_of_le w hnm ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hj
    simp
  have hrest : (List.range (m - n)).flatMap (fun j =>
      (List.range (m - 1 - (n + j))).map fun a => (m - 1 - 1 - a, true)) =
      ((List.finRange m).drop n).flatMap fun k : Fin m =>
        (List.range (m - 1 - k.val)).map fun a => (m - 1 - 1 - a, true) := by
    rw [show (List.finRange m).drop n = (List.finRange (m - n)).map (fun j => ⟨n + j, by omega⟩)
      from List.ext_getElem (by simp) fun i h1 h2 => Fin.ext (by simp), List.flatMap_map,
      ← List.map_coe_finRange_eq_range (n := m - n), List.flatMap_map]
  rw [Diagram.braidLetters, hcols, List.flatMap_append, List.flatMap_cons, List.flatMap_cons,
    List.flatMap_map, List.flatMap_map, hnew, hold, hdrop, columnLetters_sideLeft,
    columnLetters_sideRight, hrest]
  simp only [List.nil_append, List.append_assoc]

/-! ### The braid -/

/-- The product of a word is the product of the values of its letters. -/
theorem mk_eq_prod_letterVal {N : ℕ} (u : List (Fin (N - 1) × Bool)) :
    BraidGroup.mk N (FreeGroup.mk u) =
      ((u.map fun l => (l.1.val, l.2)).map (letterVal N)).prod := by
  rw [← mk_finWord]
  congr 2
  rw [finWord, List.filterMap_map]
  exact (List.filterMap_some.symm).trans
    (List.filterMap_congr fun l _ => by simp [l.1.isLt])

/-- The word with the axis, with numbered letters. -/
theorem val_axisWord :
    ((axisWord w n).map fun l => (l.1.val, l.2)) =
      (List.range m).map (fun a => (a, decide (a < n))) ++ w.map (fun l => (l.1.val, l.2)) ++
        (List.range m).reverse.map fun a => (a, true) := by
  rw [← List.map_coe_finRange_eq_range (n := m), ← List.map_reverse, List.map_map, List.map_map,
    axisWord, inwardWord, outwardWord, List.map_append, List.map_append, List.map_map,
    List.map_map, List.map_map]
  rfl

/-- The positions below `m`, cut at `n`. -/
theorem range_cut (hnm : n ≤ m) :
    List.range m = List.range n ++ (List.range (m - n)).map (n + ·) := by
  rw [← List.range_add, Nat.add_sub_cancel' hnm]

/-- A descending block of positive letters. -/
theorem prod_block {N : ℕ} (k j : ℕ) (f : ℕ → ℕ) (hf : ∀ a < j, f a = k + j - 1 - a) :
    (((List.range j).map fun a => (f a, true)).map (letterVal N)).prod =
      descProd (fun i => BraidGroup.σNat N (i + k)) j := by
  rw [← prod_range_desc_eq_descProd (BraidGroup.σNat N) k j, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
  simp [letterVal, hf a (List.mem_range.1 ha)]

/-- An ascending block of negative letters. -/
theorem prod_invBlock {N : ℕ} (k j : ℕ) :
    (((List.range j).map fun a => (k + a, false)).map (letterVal N)).prod =
      (descProd (fun i => BraidGroup.σNat N (i + k)) j)⁻¹ := by
  rw [← prod_range_inv_eq (BraidGroup.σNat N) k j, List.map_map]
  rfl

variable (s : ℕ → M) in
/-- The half twist in descending blocks, one block for each position. -/
theorem prod_blocks_eq (r : ℕ) :
    ((List.range r).map fun j => descProd (fun i => s (i + j)) (r - 1 - j)).prod =
      halfTwistDesc s (r - 1) := by
  rw [halfTwistDesc_eq_prod]
  rcases r with - | r
  · rfl
  · simp [List.range_succ, descProd]

/-- The half twist on the left of the designed grid, one strand more being present. -/
theorem prod_twist :
    ((twist m).map (letterVal (m + 1))).prod = halfTwist (BraidGroup.σNat (m + 1)) (m - 1) := by
  have ht : twist m = (List.range m).flatMap fun k =>
      (List.range (m - 1 - k)).map fun a => (m - 1 - 1 - a, true) := by
    rw [← List.map_coe_finRange_eq_range (n := m), List.flatMap_map]; rfl
  rw [← (artinFamily_σNat (m + 1)).halfTwistDesc_eq (show m - 1 ≤ m + 1 - 1 by omega),
    ← prod_blocks_eq, ht, prod_map_flatMap]
  refine congrArg List.prod (List.map_congr_left fun k hk => prod_block k _ _ fun a ha => ?_)
  have := List.mem_range.1 hk
  omega

/-- **The braid of the grid with the axis is conjugate to the word with the strand of the
axis.** -/
theorem markovEquiv_axisDiagram :
    MarkovEquiv ⟨m + 1, BraidGroup.mk (m + 1) (FreeGroup.mk (axisWord w n))⟩
      ⟨(axisDiagram w hnm (crossings w) true).braidStrands,
        BraidGroup.mk _ (FreeGroup.mk (axisDiagram w hnm (crossings w) true).braidWord)⟩ := by
  set s := BraidGroup.σNat (m + 1) with hs
  have hA : ArtinFamily s m := artinFamily_σNat (m + 1)
  set v := ((w.map fun l => (l.1.val, l.2)).map (letterVal (m + 1))).prod with hv
  set D := halfTwist s (m - 1) with hD
  have huntwist : ((untwist m).map (letterVal (m + 1))).prod = D⁻¹ := by
    rw [untwist_eq, hD, hs, ← prod_twist, List.prod_inv_reverse, List.map_reverse, List.map_map,
      List.map_map]
    congr 2
    refine List.map_congr_left fun l _ => ?_
    obtain ⟨i, b⟩ := l
    cases b <;> simp [letterVal]
  have hleft : (((List.range n).map fun a => (m - 1 - a, true)).map (letterVal (m + 1))).prod =
      descFrom s (m - 1) n := by
    rw [← prod_range_sub_eq_descFrom s (m - 1) n, List.map_map]
    exact congrArg List.prod (List.map_congr_left fun a _ => by simp [letterVal, hs])
  have hlong : (((List.range n).flatMap fun k => (List.range (m - k)).map fun a =>
      (m - 1 - a, true)).map (letterVal (m + 1))).prod =
      ((List.range n).map fun k => descProd (fun i => s (i + k)) (m - k)).prod := by
    rw [prod_map_flatMap]
    refine congrArg List.prod (List.map_congr_left fun k hk => prod_block k _ _ fun a ha => ?_)
    have := List.mem_range.1 hk
    omega
  have hshort : (((List.range (m - n)).flatMap fun j => (List.range (m - 1 - (n + j))).map fun a =>
      (m - 1 - 1 - a, true)).map (letterVal (m + 1))).prod =
      halfTwistDesc (fun i => s (i + n)) (m - n - 1) := by
    rw [prod_map_flatMap, ← prod_blocks_eq]
    refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
    have := List.mem_range.1 hj
    rw [prod_block (n + j) _ _ (fun a ha => by omega),
      show m - 1 - (n + j) = m - n - 1 - j by omega]
    simp only [hs, add_assoc, Nat.add_comm j n]
  have haxis : BraidGroup.mk (m + 1) (FreeGroup.mk (axisWord w n)) =
      ascProd s n * (descProd (fun i => s (i + n)) (m - n))⁻¹ * v * descProd s m := by
    have hin : (List.range m).map (fun a => (a, decide (a < n))) =
        (List.range n).map (fun a => (a, true)) ++
          (List.range (m - n)).map fun a => (n + a, false) := by
      rw [range_cut hnm, List.map_append, List.map_map]
      exact congrArg₂ (· ++ ·) (List.map_congr_left fun a ha => by simp [List.mem_range.1 ha])
        (List.map_congr_left fun a _ => by simp)
    rw [mk_eq_prod_letterVal, val_axisWord, hin, List.map_append, List.map_append,
      List.map_append, List.prod_append, List.prod_append, List.prod_append, ← hv, prod_invBlock,
      ascProd_eq_prod_map_range, descProd_eq_prod_reverse_range s m]
    simp only [List.map_map, Function.comp_def, letterVal, if_true, hs]
  have hgrid : (⟨(axisDiagram w hnm (crossings w) true).braidStrands,
        BraidGroup.mk _ (FreeGroup.mk (axisDiagram w hnm (crossings w) true).braidWord)⟩ :
        (N : ℕ) × BraidGroup N) =
      ⟨m + 1, halfTwist s m * (ascProd s n * (descProd (fun i => s (i + n)) (m - n))⁻¹) * v *
        D⁻¹⟩ := by
    change (⟨_, BraidGroup.mk _ (FreeGroup.mk (finWord
      (axisDiagram w hnm (crossings w) true).braidStrands
      (axisDiagram w hnm (crossings w) true).braidLetters))⟩ : (N : ℕ) × BraidGroup N) = _
    rw [braidStrands_axisDiagram, braidLetters_axisDiagram, mk_finWord]
    congr 1
    simp only [List.map_append, List.prod_append, hleft, hlong, hshort, huntwist, ← hv,
      ← prod_long_blocks s hA hnm, mul_assoc]
  have hDD : halfTwist s m = D * descProd s m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [hD, halfTwist, descProd]
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      exact hA.halfTwist_succ_eq_mul_descProd le_rfl
  rw [hgrid, haxis, hDD]
  refine Relation.EqvGen.rel _ _ (Or.inl ⟨(D * descProd s m)⁻¹, ?_⟩)
  group

end FloerLinks.GrigsbyNi
