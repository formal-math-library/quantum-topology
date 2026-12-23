/-
The relations of a gathered merged grid generate the kernel of the circles without cut strands.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.CutCircles
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedParts
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.FusedRelations

/-!
# The kernel at a vertex of the fused cube

The pairs of the deleted blocks and the relations of the gathered grid away from its corner
generate the preimage of the squares of the circles without cut strands
(`Grid.BraidGrid.IsCutVertex.span_sup_wingRelationIdeal`), and no weight of degree one of a part
without ends lies there (`Grid.BraidGrid.IsCutVertex.weight_notMem`).

## Main results

* `Grid.BraidGrid.IsCutVertex.span_sup_wingRelationIdeal`.
* `Grid.BraidGrid.IsCutVertex.weight_notMem`.
-/

open Finset Function MvPolynomial Dowlin Relation

namespace Grid.BraidGrid

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {n : ℕ} {ts : List (Fin w.length)} {N Q : ℕ}
  {W : Fin N × Fin N → MvPolynomial (Fin (size w)) ℚ} {d : Fin N × Fin N → ℕ}
  {col row : Fin (size w) → Fin N}

namespace IsCutVertex

variable (h : IsCutVertex w n ts W d col row)

include h

/-- The row of the first point of a cut strand outside the cut left ends. -/
theorem rowRest_strand {k : Fin m} (hk : (k : ℕ) < n) :
    rowRest n W (row (rowIdx w (.strand k 0))) =
      X (columnAt w k (0 : Fin (w.length + 1))) + X (colIdx w (.left k)) := by
  set D := diagram w (oriented w) with hD
  have hy : ∀ t ∈ ts, rowIdx w (.strand k 0) ∉ pointRows (blockPoint w t) :=
    rowIdx_notMem_of_ne ts fun _ _ => by simp
  have hO : D.O (colIdx w (.left k)) = rowIdx w (.strand k 0) := diagram_O w _ _
  have hlk : (col (colIdx w (.left k)) : ℕ) < n := h.col_lt_iff.2 ⟨k, hk, rfl⟩
  have hfib : ∏ x ∈ univ.filter (fun x : Fin N => ¬ n ≤ (x : ℕ)),
      W (x, row (rowIdx w (.strand k 0))) = X (colIdx w (.left k)) := by
    rw [prod_eq_single_of_mem (col (colIdx w (.left k)))
      (mem_filter.2 ⟨mem_univ _, not_le.2 hlk⟩) fun x hx hne => ?_]
    · rw [h.weight_eq _ _ (colIdx_notMem_of_ne ts fun _ _ => by simp) hy, ← hO,
        Diagram.markWeight_O]
    · obtain ⟨x, rfl⟩ := h.col_surjective x
      obtain ⟨k', -, rfl⟩ := h.col_lt_iff.1 (not_le.1 (mem_filter.1 hx).2)
      rw [h.weight_eq _ _ (colIdx_notMem_of_ne ts fun _ _ => by simp) hy,
        Diagram.markWeight_of_ne _ (fun e => hne ?_) (fun e => ?_)]
      · rw [← hO] at e
        rw [D.O.injective e]
      · rw [diagram_X] at e
        simp [rowX] at e
  have key := h.row_prod _ hy
  rw [← prod_filter_mul_prod_filter_not univ (fun x : Fin N => n ≤ (x : ℕ)), hfib, ← hO,
    Diagram.prod_markWeight_row, hO,
    show D.X.symm (rowIdx w (.strand k 0)) = columnAt w k (0 : Fin (w.length + 1)) by
      rw [Equiv.symm_apply_eq, diagram_X_columnAt]] at key
  exact mul_right_cancel₀ (X_ne_zero _) (key.trans (mul_comm _ _))

/-- The column of the last point of a cut strand outside the cut top rows. -/
theorem colRest_right {k : Fin m} (hk : (k : ℕ) < n) :
    colRest n W (col (colIdx w (.right k))) = X (colIdx w (.right k)) +
      X ((diagram w (oriented w)).O.symm ((diagram w (oriented w)).X (colIdx w (.right k)))) := by
  set D := diagram w (oriented w) with hD
  have hc : ∀ t ∈ ts, colIdx w (.right k) ∉ pointCols (blockPoint w t) :=
    colIdx_notMem_of_ne ts fun _ _ => by simp
  have hO : D.O (colIdx w (.right k)) = rowIdx w (.top k) := diagram_O w _ _
  have htk : N ≤ (row (rowIdx w (.top k)) : ℕ) + n := h.le_row_iff.2 ⟨k, hk, rfl⟩
  have hfib : ∏ y ∈ univ.filter (fun y : Fin N => ¬ (y : ℕ) + n < N),
      W (col (colIdx w (.right k)), y) = X (colIdx w (.right k)) := by
    rw [prod_eq_single_of_mem (row (rowIdx w (.top k)))
      (mem_filter.2 ⟨mem_univ _, not_lt.2 htk⟩) fun y hy hne => ?_]
    · rw [h.weight_eq _ _ hc (rowIdx_notMem_of_ne ts fun _ _ => by simp), ← hO,
        Diagram.markWeight_O]
    · obtain ⟨y, rfl⟩ := h.row_surjective y
      obtain ⟨k', -, rfl⟩ := h.le_row_iff.1 (not_lt.1 (mem_filter.1 hy).2)
      rw [h.weight_eq _ _ hc (rowIdx_notMem_of_ne ts fun _ _ => by simp),
        Diagram.markWeight_of_ne _ (fun e => hne ?_) (fun e => ?_)]
      · rw [hO] at e
        exact congrArg row e
      · rw [diagram_X] at e
        simp [rowX] at e
  have key := h.col_prod _ hc
  rw [← prod_filter_mul_prod_filter_not univ (fun y : Fin N => (y : ℕ) + n < N), hfib,
    Diagram.prod_markWeight_col] at key
  exact mul_right_cancel₀ (X_ne_zero _) (key.trans (mul_comm _ _))

variable {v : List (Fin (m - 1) × Bool)} (hv : v.length = w.length)
  (hpos : ∀ t : Fin w.length, ((v.get (t.cast hv.symm)).1 : ℕ) = BraidGrid.pos w t)
  (s : (Braid.closureDiagram v).State)
  (hts : ∀ t, t ∈ ts ↔ smoothingChoice w v hv s t = false)

include hpos hts

/-- A row outside the cut top rows, outside the cut left ends, goes into the squares. -/
theorem rowRest_mem {y : Fin (size w)} (hy : (row y : ℕ) + n < N) :
    killStrands w v n s (circleAlgHom w v s (rowRest n W (row y))) ∈
      variableSquaresIdeal ℚ (FreeCircle w v n s) := by
  by_cases hk : ∃ k : Fin m, (k : ℕ) < n ∧ y = rowIdx w (.strand k 0)
  · obtain ⟨k, hk, rfl⟩ := hk
    have hnext := IsMergedVertex.circleAlgHom_next hv hpos s hts
      (c := columnAt w k (0 : Fin (w.length + 1))) fun t _ hm => by
        obtain ⟨e, he⟩ := (mem_pointCols_blockPoint w).1 hm
        exact (columnAt_ne w k _).2 t e he
    rw [diagram_X_columnAt, symm_O_rowIdx, show colO w (.strand k 0) = .left k by simp [colO]]
      at hnext
    rw [h.rowRest_strand hk, map_add, ← hnext, map_add, killStrands_circleAlgHom_left w v s hk,
      add_zero]
    exact Ideal.zero_mem _
  · have hu : IsUnit (∏ x ∈ univ.filter (fun x : Fin N => ¬ n ≤ (x : ℕ)), W (x, row y)) := by
      refine IsUnit.prod_iff.2 fun x hx => h.isUnit _ ?_
      obtain ⟨x, rfl⟩ := h.col_surjective x
      obtain ⟨k, hkn, rfl⟩ := h.col_lt_iff.1 (not_le.1 (mem_filter.1 hx).2)
      refine (h.left_cells k).2.2 _ (fun e => hk ⟨k, hkn, ?_⟩) fun e => ?_
      · exact h.row_inj _ y (rowIdx_notMem_of_ne ts fun _ _ => by simp) e
      · rw [e] at hy
        have := h.le_row_iff.2 ⟨k, hkn, rfl⟩
        omega
    refine (Ideal.unit_mul_mem_iff_mem _
      ((hu.map (circleAlgHom w v s)).map (killStrands w v n s))).1 ?_
    rw [← map_mul, ← map_mul, mul_comm, rowRest, prod_filter_mul_prod_filter_not univ]
    have hprod := (h.circleAlgHom_prod hv hpos s hts ((diagram w (oriented w)).O.symm y) y).1
    rw [Equiv.apply_symm_apply] at hprod
    rw [hprod, map_mul, map_pow]
    exact Ideal.mul_mem_left _ _ (sq_killStrands_X_mem w v s _)

/-- A column outside the cut left ends, outside the cut top rows, goes into the squares. -/
theorem colRest_mem {x : Fin (size w)} (hx : n ≤ (col x : ℕ)) :
    killStrands w v n s (circleAlgHom w v s (colRest n W (col x))) ∈
      variableSquaresIdeal ℚ (FreeCircle w v n s) := by
  by_cases hk : ∃ k : Fin m, (k : ℕ) < n ∧ x = colIdx w (.right k)
  · obtain ⟨k, hk, rfl⟩ := hk
    have hnext := IsMergedVertex.circleAlgHom_next hv hpos s hts (c := colIdx w (.right k))
      (colIdx_notMem_of_ne ts fun _ _ => by simp)
    have h0 : killStrands w v n s (circleAlgHom w v s (X (colIdx w (.right k)))) = 0 := by
      rw [circleAlgHom_X, colArc_right w v hv hpos, map_mul, killStrands_X_strand w v s hk,
        mul_zero]
    rw [h.colRest_right hk, map_add, hnext, map_add, h0, add_zero]
    exact Ideal.zero_mem _
  · have hu : IsUnit (∏ y ∈ univ.filter (fun y : Fin N => ¬ (y : ℕ) + n < N), W (col x, y)) := by
      refine IsUnit.prod_iff.2 fun y hy => h.isUnit _ ?_
      obtain ⟨y, rfl⟩ := h.row_surjective y
      obtain ⟨k, hkn, rfl⟩ := h.le_row_iff.1 (not_lt.1 (mem_filter.1 hy).2)
      refine (h.top_cells k).2 _ (fun e => ?_) fun e => hk ⟨k, hkn, ?_⟩
      · rw [e] at hx
        have := h.col_lt_iff.2 ⟨k, hkn, rfl⟩
        omega
      · exact h.col_inj _ x (colIdx_notMem_of_ne ts fun _ _ => by simp) e
    refine (Ideal.unit_mul_mem_iff_mem _
      ((hu.map (circleAlgHom w v s)).map (killStrands w v n s))).1 ?_
    rw [← map_mul, ← map_mul, mul_comm, colRest, prod_filter_mul_prod_filter_not univ,
      (h.circleAlgHom_prod hv hpos s hts x x).2, map_mul, map_pow]
    exact Ideal.mul_mem_left _ _ (sq_killStrands_X_mem w v s _)

variable (hN : Q + 1 + (n - 1) = N)

include hN

/-- The relations of the gathered grid go into the squares. -/
theorem wingRelationIdeal_le :
    wingRelationIdeal (cutWeight w n Q W) ≤
      (variableSquaresIdeal ℚ (FreeCircle w v n s)).comap (cutCircleHom w v n s) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨⟨a, b⟩, hne, rfl⟩
  have hcf : ∀ a : Fin (Q + 1), ∃ x, colFold (Nat.succ_pos Q) (n - 1) (col x) = a := fun a => by
    obtain ⟨x, hx⟩ := h.col_surjective
      ⟨if (a : ℕ) = 0 then 0 else a + (n - 1), by split_ifs <;> omega⟩
    refine ⟨x, Fin.ext ?_⟩
    rw [hx]
    simp only [val_colFold]
    have := a.isLt
    split_ifs <;> omega
  have hrf : ∀ b : Fin (Q + 1), ∃ y, rowFold (Nat.succ_pos Q) (row y) = b := fun b => by
    obtain ⟨y, hy⟩ := h.row_surjective ⟨b, by omega⟩
    refine ⟨y, Fin.ext ?_⟩
    rw [hy]
    simp only [val_rowFold]
    have := b.isLt
    omega
  obtain ⟨x, rfl⟩ := hcf a
  obtain ⟨y, rfl⟩ := hrf b
  rw [SetLike.mem_coe, Ideal.mem_comap]
  by_cases hx : n ≤ (col x : ℕ)
  · by_cases hy : (row y : ℕ) + n < N
    · rw [h.potentialDerivative_inner hN hx hy, cutCircleHom_cutHom w v s hv hpos]
      exact squareIdeal_le_comap_killStrands w v s
        (h.relationIdeal_le hv hpos s hts (potentialDerivative_mem_relationIdeal W _))
    · rw [(h.rowFold_eq_last_iff hN _).2 (by omega), h.potentialDerivative_wingRow hN hx,
        map_neg, cutCircleHom_cutHom w v s hv hpos]
      exact neg_mem (h.colRest_mem hv hpos s hts hx)
  · rw [(h.colFold_eq_zero_iff hN _).2 (by omega)] at hne ⊢
    have hy : (row y : ℕ) + n < N := by
      by_contra hy
      exact hne (Prod.ext rfl ((h.rowFold_eq_last_iff hN _).2 (by omega)))
    rw [h.potentialDerivative_wingCol hN hy, cutCircleHom_cutHom w v s hv hpos]
    exact h.rowRest_mem hv hpos s hts hy

/-- **The pairs and the relations generate the kernel** of the circles without cut strands. -/
theorem span_sup_wingRelationIdeal :
    Ideal.span {x | ∃ p ∈ cutPairs w n ts, x = p.1 ∨ x = p.2} ⊔
        wingRelationIdeal (cutWeight w n Q W) =
      (variableSquaresIdeal ℚ (FreeCircle w v n s)).comap (cutCircleHom w v n s) := by
  refine le_antisymm (sup_le (Ideal.span_le.2 ?_) (h.wingRelationIdeal_le hv hpos s hts hN)) ?_
  · rintro x ⟨p, hp, hx⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hp
    rw [SetLike.mem_coe, Ideal.mem_comap]
    rcases hx with rfl | rfl <;> rw [cutCircleHom_cutHom w v s hv hpos]
    · simp [(IsMergedVertex.circleAlgHom_pair hv hpos s hts ht).1]
    · simp [(IsMergedVertex.circleAlgHom_pair hv hpos s hts ht).2]
  set I := Ideal.span {x | ∃ p ∈ cutPairs w n ts, x = p.1 ∨ x = p.2} ⊔
    wingRelationIdeal (cutWeight w n Q W) with hI
  set J := I.comap (cutHom w n) with hJ
  set D := diagram w (oriented w) with hD
  have h2 : IsUnit (2 : MvPolynomial (Fin (size w)) ℚ) := by
    rw [← map_ofNat MvPolynomial.C 2]
    exact (Ne.isUnit two_ne_zero).map MvPolynomial.C
  have hlink : ∀ c, (∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) →
      (∀ k : Fin m, (k : ℕ) < n → c ≠ colIdx w (.left k)) → X (D.O.symm (D.X c)) - X c ∈ J := by
    intro c hc hk
    have hx : n ≤ (col c : ℕ) := by
      by_contra hlt
      obtain ⟨k, hk', rfl⟩ := h.col_lt_iff.1 (not_le.1 hlt)
      exact hk k hk' rfl
    have hy : (row (D.X c) : ℕ) + n < N := by
      by_contra hge
      obtain ⟨k, hk', e⟩ := h.le_row_iff.1 (not_lt.1 hge)
      refine hk k hk' (D.X.injective ?_)
      rw [e, diagram_X]
      rfl
    rw [hJ, Ideal.mem_comap, ← Diagram.potentialDerivative_markWeight,
      ← h.potentialDerivative_eq hc (IsMergedVertex.X_notMem hc),
      ← h.potentialDerivative_inner hN hx hy]
    exact Ideal.mem_sup_right (potentialDerivative_mem_wingRelationIdeal _ fun e =>
      absurd ((h.colFold_eq_zero_iff hN _).1 (congrArg Prod.fst e)) (not_lt.2 hx))
  have hleft : ∀ k : Fin m, (k : ℕ) < n → X (colIdx w (.left k)) ∈ J := by
    intro k hk
    have hy : (row (rowIdx w (.strand k 0)) : ℕ) + n < N := by
      by_contra hge
      obtain ⟨k', -, e⟩ := h.le_row_iff.1 (not_lt.1 hge)
      simp at e
    have hsum : X (columnAt w k (0 : Fin (w.length + 1))) + X (colIdx w (.left k)) ∈ J := by
      rw [hJ, Ideal.mem_comap, ← h.rowRest_strand hk, ← h.potentialDerivative_wingCol hN hy]
      exact Ideal.mem_sup_right (potentialDerivative_mem_wingRelationIdeal _ fun e => by
        have := (h.rowFold_eq_last_iff hN _).1 (congrArg Prod.snd e :)
        omega)
    have hdiff := hlink (columnAt w k (0 : Fin (w.length + 1))) (fun t _ hm => by
      obtain ⟨e, he⟩ := (mem_pointCols_blockPoint w).1 hm
      exact (columnAt_ne w k _).2 t e he) fun k' _ => (columnAt_ne w k _).1 k'
    rw [diagram_X_columnAt, symm_O_rowIdx,
      show colO w (.strand k 0) = .left k by simp [colO]] at hdiff
    refine (Ideal.unit_mul_mem_iff_mem J h2).1 ?_
    convert add_mem hsum hdiff using 1
    ring
  have hright : ∀ k : Fin m, (k : ℕ) < n → X (colIdx w (.right k)) ∈ J := by
    intro k hk
    have := hleft k hk
    rw [hJ, Ideal.mem_comap, cutHom_X_left w hk, neg_mem_iff] at this
    rw [hJ, Ideal.mem_comap, show (X (colIdx w (.right k)) : MvPolynomial (Fin (size w)) ℚ) =
      X (⟨colIdx w (.right k), fun _ _ e => by simp at e⟩ : CutVar w n).1 from rfl, cutHom_X]
    exact this
  have hnx : ∀ c, (∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) →
      X (D.O.symm (D.X c)) - X c ∈ J := by
    intro c hc
    by_cases hk : ∃ k : Fin m, (k : ℕ) < n ∧ c = colIdx w (.left k)
    · obtain ⟨k, hk, rfl⟩ := hk
      rw [diagram_X, show rowX w (oriented w) (.left k) = .top k from rfl, symm_O_rowIdx]
      exact sub_mem (hright k hk) (hleft k hk)
    · push Not at hk
      exact hlink c hc hk
  have hpair : ∀ t ∈ ts, defectForm w t ∈ J ∧ totalForm w t ∈ J := fun t ht => by
    constructor <;> rw [hJ, Ideal.mem_comap] <;> refine Ideal.mem_sup_left (Ideal.subset_span
      ⟨_, List.mem_map_of_mem ht, ?_⟩)
    exacts [Or.inl rfl, Or.inr rfl]
  have hin : ∀ t ∈ ts, X (colIdx w (.step t (lo w t))) + X (colIdx w (.step t (hi w t))) ∈ J :=
    fun t ht => by
      refine (Ideal.unit_mul_mem_iff_mem J h2).1 ?_
      convert add_mem (hpair t ht).1 (hpair t ht).2 using 1
      simp only [defectForm, totalForm]
      ring
  have hgo : ∀ t ∈ ts, X (colW w t) + X (colE w t) ∈ J := fun t ht => by
    refine (Ideal.unit_mul_mem_iff_mem J h2).1 ?_
    convert sub_mem (hpair t ht).2 (hpair t ht).1 using 1
    simp only [defectForm, totalForm]
    ring
  let q := Ideal.Quotient.mk J
  have hq : ∀ c, (∀ t ∈ ts, c ∉ pointCols (blockPoint w t)) →
      q (X (D.O.symm (D.X c))) = q (X c) := fun c hc => Ideal.Quotient.eq.2 (hnx c hc)
  have hq1 : ∀ t ∈ ts, q (X (colIdx w (.step t (lo w t)))) =
      -q (X (colIdx w (.step t (hi w t)))) := fun t ht =>
    eq_neg_of_add_eq_zero_left ((map_add q _ _).symm.trans
      (Ideal.Quotient.eq_zero_iff_mem.2 (hin t ht)))
  have hsq : ∀ a, X a ^ 2 ∈ J := by
    intro a
    by_cases hy : (row (D.O a) : ℕ) + n < N
    · refine (Ideal.unit_mul_mem_iff_mem J h2).1 (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
      rw [map_mul, map_pow, map_ofNat, ← h.map_prod_row q hq hq1 a,
        Ideal.Quotient.eq_zero_iff_mem, hJ, Ideal.mem_comap, ← h.cutWeight_row hN hy]
      have h0 : ∏ p, cutWeight w n Q W (0, p) = 0 :=
        prod_eq_zero (mem_univ (Fin.last Q)) (h.cutWeight_corner hN)
      rw [← sub_zero (∏ p, cutWeight w n Q W (p, rowFold (Nat.succ_pos Q) (row (D.O a)))), ← h0,
        ← mul_potentialDerivative (cutWeight w n Q W)
          (0, rowFold (Nat.succ_pos Q) (row (D.O a)))]
      exact Ideal.mul_mem_left _ _ (Ideal.mem_sup_right
        (potentialDerivative_mem_wingRelationIdeal _ fun e => by
          have := (h.rowFold_eq_last_iff hN _).1 (congrArg Prod.snd e :)
          omega))
    · obtain ⟨k, hk, e⟩ := h.le_row_iff.1 (not_lt.1 hy)
      obtain rfl : a = colIdx w (.right k) := D.O.injective
        (e.trans (diagram_O w (oriented w) (.right k)).symm)
      exact Ideal.pow_mem_of_mem J (hright k hk) 2 two_pos
  have hle :
      (squareIdeal ℚ ((Braid.closureDiagram v).Circle s)).comap (circleAlgHom w v s) ≤ J := by
    refine comap_squareIdeal_le w v hv hpos s (fun a c hc e => ?_) (fun t e hr => ?_)
      (fun t hr => hin t ((hts t).2 hr)) (fun t hr => hgo t ((hts t).2 hr))
      fun a c => sub_mem (hsq a) (hsq c)
    · have hmem : ∀ t, c ∉ pointCols (blockPoint w t) := fun t ht => by
        obtain ⟨b, rfl⟩ := (mem_pointCols_blockPoint w).1 ht
        cases b
        · exact (hc t).1 rfl
        · exact (hc t).2 rfl
      have hX := diagram_X_eq_of_notMem w (oriented w) (crossings w) (c := (colIdx w).symm c)
        (i := D.X c) (by simpa using fun t ht => absurd ht (hmem t)) (by simp [hD])
      simp only [OrderIso.apply_symm_apply] at hX
      have := hnx c fun t _ => hmem t
      rwa [hX, ← e, show (diagram w (crossings w)).O = D.O from rfl, Equiv.symm_apply_apply]
        at this
    · have ht : t ∉ ts := fun ht => by simp [(hts t).1 ht] at hr
      have := hnx (colIdx w (.exit t e)) (colIdx_exit_notMem_of_notMem ht e)
      rwa [diagram_X, show rowX w (oriented w) (.exit t e) = .block t (!(sgn w t ^^ e)) by
        simp [rowX, oriented], symm_O_block] at this
  intro f hf
  obtain ⟨f, rfl⟩ := cutHom_surjective w f
  rw [Ideal.mem_comap, cutCircleHom_cutHom w v s hv hpos] at hf
  exact comap_killStrands_circleAlgHom_le w v s hv ⟨⟨0, h.pos.trans_le h.le⟩, h.pos⟩ hle hleft hf

/-- **No weight of degree one of a part without ends** lies in the kernel. -/
theorem weight_notMem {T : Set (Fin (Q + 1) × Fin (Q + 1))}
    (hT : IsWingPart (cutDegree n Q d) T) (hin : ∀ p ∈ T, p.1 ≠ 0 ∧ p.2 ≠ Fin.last Q)
    {p : Fin (Q + 1) × Fin (Q + 1)} (hp : p ∈ T) (hd : cutDegree n Q d p = 1) :
    cutCircleHom w v n s (cutWeight w n Q W p) ∉ variableSquaresIdeal ℚ (FreeCircle w v n s) := by
  classical
  intro hmem
  obtain ⟨hp1, hp2⟩ := hin p hp
  obtain ⟨a, b⟩ := p
  obtain ⟨x', y', hxy, rfl, rfl⟩ := exists_of_cutDegree_pos (hd ▸ one_pos)
  obtain ⟨x, rfl⟩ := h.col_surjective x'
  obtain ⟨y, rfl⟩ := h.row_surjective y'
  have hd' : d (col x, row y) = 1 := by
    rw [← hd]
    refine (sum_eq_single (col x, row y) (fun z hz hne => absurd (Prod.ext ?_ ?_) hne)
      (by simp)).symm
    exacts [colFold_inj hN hp1 (mem_filter.1 hz).2.1, rowFold_inj hN hp2 (mem_filter.1 hz).2.2]
  rw [cutWeight, foldWeight_of_unique _ (fun _ e => colFold_inj hN hp1 e)
      (fun _ e => rowFold_inj hN hp2 e), comp_apply, cutCircleHom_cutHom w v s hv hpos] at hmem
  set ψ := (killStrands w v n s).comp (circleAlgHom w v s) with hψ
  have hhom : (ψ (W (col x, row y))).IsHomogeneous 1 := by
    rw [aeval_unique ψ]
    have hX : ∀ i, ((ψ ∘ X) i).IsHomogeneous 1 := fun i => by
      simp only [comp_apply, hψ, AlgHom.comp_apply, circleAlgHom_X, map_mul]
      rw [show killStrands w v n s (C _) = C _ from aeval_C _ _]
      simpa using (isHomogeneous_C _ _).mul (isHomogeneous_killStrands_X w v s _)
    have := (h.isHomogeneous (col x, row y)).aeval (n := 1) (ψ ∘ X) hX
    rwa [hd', one_mul] at this
  have h0 : killStrands w v n s (circleAlgHom w v s (W (col x, row y))) = 0 :=
    eq_zero_of_mem_variableSquaresIdeal hhom hmem
  -- so the circle of the column carries a cut strand
  have hdvd := (h.circleAlgHom_dvd hv hpos s hts ((diagram w (oriented w)).O.symm y) x).2
  rw [Equiv.apply_symm_apply] at hdvd
  set r := (Braid.closureDiagram v).circleOf s (colArc w v x) with hr
  have h2 : IsUnit (2 : MvPolynomial ((Braid.closureDiagram v).Circle s) ℚ) := by
    rw [← map_ofNat MvPolynomial.C 2]
    exact (Ne.isUnit two_ne_zero).map MvPolynomial.C
  rw [IsUnit.dvd_mul_left h2, dvd_prime_pow (MvPolynomial.X_prime (i := r))] at hdvd
  obtain ⟨i, -, u, hu⟩ := hdvd
  have hcut : killStrands w v n s (X r) = 0 := by
    have e := congrArg (killStrands w v n s) hu
    rw [map_mul, h0, zero_mul, map_pow] at e
    exact eq_zero_of_pow_eq_zero e.symm
  obtain ⟨k, hk, hkr⟩ : ∃ k : Fin m, (k : ℕ) < n ∧
      (Braid.closureDiagram v).circleOf s (colArc w v (colIdx w (.left k))) = r := by
    by_contra hfree
    push Not at hfree
    exact X_ne_zero _ ((killStrands_X_free w v n s ⟨r, hfree⟩).symm.trans hcut)
  have hjoin := (eqvGen_smoothingJoin_iff w v hv hpos s _ _).2 hkr
  have hiff : ∀ a c, EqvGen ((diagram w (crossings w)).SmoothingJoin (colW w) (colE w)
      (smoothingChoice w v hv s)) a c →
      (outCell w n Q col row a ∈ T ↔ outCell w n Q col row c ∈ T) := by
    intro a c e
    induction e with
    | rel a c e => exact h.mem_iff_of_smoothingJoin hN hT hin hts e
    | refl a => rfl
    | symm a c _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hxT : outCell w n Q col row x ∈ T :=
    hT.mem_col _ hp hp1 (gatherRow Q row ((diagram w (oriented w)).O x))
      (cutDegree_pos (z := (col x, row ((diagram w (oriented w)).O x))) (h.pos_O x))
  exact (hin _ ((hiff _ _ hjoin).2 hxT)).1 ((h.gatherCol_eq_zero_iff hN).2 ⟨k, hk, rfl⟩)

end IsCutVertex

end Grid.BraidGrid
