/-
The braid of the designed grid with the axis in the other direction.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.AxisStrand.GridWord

/-!
# The braid of the designed grid with the downward axis

For the direction `false` the left column of the rectangle brings the strand of the axis up over
the first `n` closing arcs, and each of these arcs passes under it in the half twist on the right.
The braid is conjugate to the mirror image of the braid of `axisWord` of the mirrored word: the
loop of the last strand round all others commutes with every word in the first strands.

## Main results

* `FloerLinks.GrigsbyNi.braidLetters_axisDiagram_false`: the crossings of the grid.
* `FloerLinks.GrigsbyNi.markovEquiv_axisDiagram_false`: the braid.
-/

namespace FloerLinks.GrigsbyNi

open Grid Grid.BraidGrid Garside Braid

variable {G : Type*} [Group G]

/-- An ascending product, cut. -/
theorem ascProd_cut (s : ℕ → G) (n j : ℕ) :
    ascProd s (n + j) = ascProd s n * ascProd (fun i => s (i + n)) j := by
  induction j with
  | zero => simp [ascProd]
  | succ j ih => rw [← add_assoc, ascProd_succ, ih, ascProd_succ, mul_assoc, Nat.add_comm j n]

/-- A descending product, cut. -/
theorem descProd_cut (s : ℕ → G) (n j : ℕ) :
    descProd s (n + j) = descProd (fun i => s (i + n)) j * descProd s n := by
  induction j with
  | zero => simp [descProd]
  | succ j ih => rw [← add_assoc, descProd_succ, ih, descProd_succ, mul_assoc, Nat.add_comm j n]

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hnm : n ≤ m)

/-- An old row below the lower row of the rectangle. -/
theorem not_sideCheck_lt {i : Fin (size w)} (h : (i : ℕ) < size w - n) (d : Bool) :
    ¬ axisSideRow w (n := n) d < axisRow w (n := n) i := by
  cases d <;> simp only [Fin.lt_def, axisSideRow, axisRow, Bool.false_eq_true, if_false, if_true]
    <;> split_ifs <;> omega

include hnm in
/-- A row that is not a closing arc is below the lower row of the rectangle. -/
theorem rowIdx_lt_of_ne_top {x : Row w} (h : ∀ k : Fin m, (k : ℕ) < n → x ≠ .top k) :
    (rowIdx w x : ℕ) < size w - n := by
  refine Nat.lt_of_not_le fun hle => ?_
  obtain ⟨k, hk, e⟩ := exists_top_of_le w hnm hle
  exact h k hk ((rowIdx w).injective e)

/-- A column keeps its crossings if both of its rows are below the rectangle's lower row. -/
theorem columnLetters_axisCol_low {c : Col w}
    (hX : ∀ k : Fin m, (k : ℕ) < n → rowX w (crossings w) c ≠ .top k)
    (hO : ∀ k : Fin m, (k : ℕ) < n → rowO w c ≠ .top k) :
    (axisDiagram w hnm (crossings w) false).columnLetters (axisCol w (n := n) (colIdx w c)) =
      (diagram w (crossings w)).columnLetters (colIdx w c) :=
  columnLetters_axisCol_same w hnm
    (by rw [diagram_X]; exact not_sideCheck_lt w (rowIdx_lt_of_ne_top w hnm hX) _)
    (by rw [diagram_O]; exact not_sideCheck_lt w (rowIdx_lt_of_ne_top w hnm hO) _)

/-- The left column of the rectangle. -/
theorem columnLetters_sideLeft_false :
    (axisDiagram w hnm (crossings w) false).columnLetters (axisSideCol w hnm false) =
      (List.range n).map fun a => (m - n + a, false) := by
  have hcut := cut_le_size w hnm
  have hsize := le_size w
  have hX : (axisDiagram w hnm (crossings w) false).X (axisSideCol w hnm false) =
      axisSideRow w (n := n) false := by rw [axisDiagram_X_side]; rfl
  have hO : (axisDiagram w hnm (crossings w) false).O (axisSideCol w hnm false) =
      axisSideRow w (n := n) true := by rw [axisDiagram_O_side]; rfl
  have hc : (axisSideCol w hnm false : ℕ) = 0 := by simp [axisSideCol]
  rw [Diagram.columnLetters, hX, hO, if_pos (by simp [axisSideRow, Fin.lt_def]), hc,
    card_filter_rowsBefore_axisDiagram w hnm 0 0 (by simp),
    card_filter_rowsBefore_axisDiagram w hnm 0 0 (by simp), rowsBefore_zero]
  have hinj : Function.Injective fun k : Fin m => rowIdx w (.top k) :=
    fun a b e => Row.top.inj ((rowIdx w).injective e)
  have e1 : (Finset.univ.filter fun k : Fin m =>
      axisSideRow w (n := n) false < axisRow w (n := n) (rowIdx w (.top k)) ∧
        axisRow w (n := n) (rowIdx w (.top k)) < axisSideRow w (n := n) true).card = n := by
    rw [show (Finset.univ.filter _) = Finset.univ.filter fun k : Fin m => (k : ℕ) < n from
      Finset.filter_congr fun k _ => ?_, Fin.card_filter_val_lt, min_eq_right hnm]
    have := k.isLt
    simp only [Fin.lt_def, axisSideRow, axisRow, rowIdx_top_val, Bool.false_eq_true, if_false,
      if_true]
    split_ifs <;> omega
  have e2 : (Finset.univ.filter fun k : Fin m =>
      axisRow w (n := n) (rowIdx w (.top k)) < axisSideRow w (n := n) false).card = m - n := by
    rw [show (Finset.univ.filter _) = (Finset.univ.filter fun k : Fin m => (k : ℕ) < n)ᶜ from ?_,
      Finset.card_compl, Fin.card_filter_val_lt, Fintype.card_fin, min_eq_right hnm]
    ext k
    have := k.isLt
    simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
      axisSideRow, axisRow, rowIdx_top_val, Bool.false_eq_true, if_false]
    split_ifs <;> omega
  simp only [Finset.filter_image, Finset.card_image_of_injective _ hinj, e1, e2, true_or,
    decide_true, Bool.not_false, Bool.true_xor, Bool.not_true, lt_self_iff_false, false_and,
    if_false, add_zero]

/-- The first `n` closing arcs keep their crossings on the left. -/
theorem columnLetters_axisCol_left_false (k : Fin m) :
    (axisDiagram w hnm (crossings w) false).columnLetters
        (axisCol w (n := n) (colIdx w (.left k))) =
      (diagram w (crossings w)).columnLetters (colIdx w (.left k)) := by
  by_cases hk : (k : ℕ) < n
  · have hv : (axisCol w (n := n) (colIdx w (.left k)) : ℕ) = k + 1 := by
      simp [axisCol, colIdx_left_val, hk]
    refine columnLetters_axisCol_same w hnm ?_ ?_ <;>
      rw [show decide ((axisCol w (n := n) (colIdx w (.left k)) : ℕ) = 0 ∨
        n + 1 < (axisCol w (n := n) (colIdx w (.left k)) : ℕ)) = false from
          decide_eq_false (by omega)] <;>
      exact not_sideCheck_true_lt w _
  · exact columnLetters_axisCol_low w hnm
      (fun k' hk' e => hk (by rw [show k = k' from Row.top.inj e]; exact hk'))
      fun k' _ e => by simp [rowO] at e

/-- Each of the first `n` closing arcs also goes up under the lower row of the rectangle. -/
theorem columnLetters_axisCol_right_false (k : Fin m) :
    (axisDiagram w hnm (crossings w) false).columnLetters
        (axisCol w (n := n) (colIdx w (.right k))) =
      (List.range (if (k : ℕ) < n then m - k else m - 1 - k)).map
        fun a => ((k : ℕ) + a, false) := by
  by_cases hk : (k : ℕ) < n
  swap
  · rw [if_neg hk, columnLetters_axisCol_low w hnm (fun k' _ e => by simp [rowX] at e)
      fun k' hk' e => hk (by rw [show k = k' from Row.top.inj e]; exact hk'),
      columnLetters_right]
  have hkm := k.isLt
  set j := colIdx w (.right k) with hj
  have hX : (diagram w (crossings w)).X j = rowIdx w (.strand k (Fin.last w.length)) := by
    rw [hj, diagram_X]; rfl
  have hO : (diagram w (crossings w)).O j = rowIdx w (.top k) := by rw [hj, diagram_O]; rfl
  have hXlow : (rowIdx w (.strand k (Fin.last w.length)) : ℕ) < size w - n :=
    rowIdx_lt_of_ne_top w hnm (by simp)
  have hjn : n ≤ (j : ℕ) := Nat.le_of_not_lt fun hlt => by
    have he : colIdx w (.left ⟨j, by omega⟩) = j := Fin.ext (colIdx_left_val w ⟨j, by omega⟩)
    simpa [hj] using (colIdx w).injective (he.trans hj)
  have h : ∀ i : Fin (size w), (axisCol w (n := n) i : ℕ) < (axisCol w (n := n) j : ℕ) ↔
      (i : ℕ) < j := fun i => by simp only [axisCol]; split_ifs <;> omega
  have hd : decide ((axisCol w (n := n) j : ℕ) = 0 ∨ n + 1 < (axisCol w (n := n) j : ℕ)) = true :=
    decide_eq_true (by simp only [axisCol]; split_ifs <;> omega)
  have hXO : rowIdx w (.strand k (Fin.last w.length)) < rowIdx w (.top k) := by
    rw [Fin.lt_def, rowIdx_top_val]; omega
  have hs1 : axisRow w (n := n) (rowIdx w (.strand k (Fin.last w.length))) <
      axisSideRow w (n := n) false := by
    simp only [Fin.lt_def, axisSideRow, axisRow, Bool.false_eq_true, if_false]
    split_ifs; omega
  have hs2 : axisSideRow w (n := n) false < axisRow w (n := n) (rowIdx w (.top k)) := by
    simp only [Fin.lt_def, axisSideRow, axisRow, rowIdx_top_val, Bool.false_eq_true, if_false]
    split_ifs <;> omega
  have hb : (((diagram w (crossings w)).rowsBefore j).filter fun i =>
      (diagram w (crossings w)).X j < i ∧ i < (diagram w (crossings w)).O j).card = m - 1 - k := by
    have := congrArg List.length (columnLetters_right w k)
    rw [← hj, Diagram.columnLetters, hX, hO, if_pos hXO] at this
    rw [hX, hO]
    simpa using this
  have hp : (((diagram w (crossings w)).rowsBefore j).filter fun i =>
      i < (diagram w (crossings w)).X j).card = k := by
    rw [hX, hj, card_rowsBefore]
    simp only [(rowIdx w).lt_iff_lt]
    rw [card_filter_eq_card_map w (fun k' => Row.strand k' (Fin.last _))
      (fun a b hab => (Row.strand.inj hab).1) (Finset.Iio k) fun x => ?_, Fin.card_Iio]
    rw [alive_right_iff]
    simp only [Finset.mem_Iio]
    constructor
    · rintro ⟨⟨k', -, rfl⟩ | ⟨k', -, rfl⟩, h⟩
      · rw [row_lt w (rowKey_top w k') (rowKey_strand w k _)] at h
        omega
      · rw [row_lt w (rowKey_strand w k' _) (rowKey_strand w k _)] at h
        exact ⟨k', by rw [Fin.lt_def]; omega, rfl⟩
    · rintro ⟨k', hkk', rfl⟩
      refine ⟨Or.inr ⟨k', hkk'.le, rfl⟩, ?_⟩
      rw [Fin.lt_def] at hkk'
      rw [row_lt w (rowKey_strand w k' _) (rowKey_strand w k _)]
      omega
  rw [hX] at hb hp
  rw [hO] at hb
  simp only [Diagram.columnLetters, axisDiagram_X, axisDiagram_O, hX, hO,
    (axisRow_strictMono w (n := n)).lt_iff_lt, card_filter_rowsBefore_axisDiagram w hnm _ _ h, hd,
    Bool.not_false, Bool.true_xor, Bool.not_true, if_pos hXO, hs1, hs2, and_self, if_true, hb, hp,
    if_neg hs1.not_gt, add_zero, if_pos hk, show m - 1 - (k : ℕ) + 1 = m - k by omega]

/-- **The crossings of the grid with the downward axis.** -/
theorem braidLetters_axisDiagram_false :
    (axisDiagram w hnm (crossings w) false).braidLetters =
      (List.range n).map (fun a => (m - n + a, false)) ++
        (twist m ++ w.map (fun l => (l.1.val, l.2)) ++
          ((List.finRange m).reverse.flatMap fun k : Fin m =>
            (List.range (if (k : ℕ) < n then m - k else m - 1 - k)).map
              fun a => ((k : ℕ) + a, false))) := by
  set D := diagram w (crossings w) with hD
  set H := axisDiagram w hnm (crossings w) false with hH
  have hall : ((List.finRange (size w)).flatMap fun j => H.columnLetters (axisCol w (n := n) j)) =
      twist m ++ w.map (fun l => (l.1.val, l.2)) ++
        ((List.finRange m).reverse.flatMap fun k : Fin m =>
          (List.range (if (k : ℕ) < n then m - k else m - 1 - k)).map
            fun a => ((k : ℕ) + a, false)) := by
    rw [← map_colIdx_colList, List.flatMap_map, colList, List.flatMap_append, List.flatMap_append,
      List.flatMap_map, List.flatMap_map, List.flatMap_assoc, twist]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) ?_
    · exact List.flatMap_congr fun k _ => by
        rw [hH, columnLetters_axisCol_left_false, columnLetters_left]
    · have hw : (List.finRange w.length).flatMap (fun t => [(pos w t, sgn w t)]) =
          w.map fun l => (l.1.val, l.2) := by
        rw [← List.map_eq_flatMap]
        exact List.ext_getElem (by simp) fun i h1 h2 => by simp [pos, sgn]
      rw [← hw]
      refine List.flatMap_congr fun t _ => ?_
      have hstep : ∀ k, H.columnLetters (axisCol w (n := n) (colIdx w (.step t k))) = [] :=
        fun k => (columnLetters_axisCol_low w hnm (fun k' _ e => by simp [rowX] at e)
          fun k' _ e => by simp only [rowO] at e; split_ifs at e).trans (columnLetters_step w t k)
      have hexit : ∀ u, H.columnLetters (axisCol w (n := n) (colIdx w (.exit t u))) =
          D.columnLetters (colIdx w (.exit t u)) := fun u =>
        columnLetters_axisCol_low w hnm (fun k' _ e => by simp [rowX] at e)
          fun k' _ e => by simp [rowO] at e
      simp [List.flatMap_append, List.flatMap_map, hstep, hexit, hD, columnLetters_exit_false,
        columnLetters_exit_true]
    · exact List.flatMap_congr fun k _ => columnLetters_axisCol_right_false w hnm k
  rw [Diagram.braidLetters, finRange_axisCols w hnm, List.flatMap_append, List.flatMap_cons,
    List.flatMap_cons, List.flatMap_map, List.flatMap_map, columnLetters_sideLeft_false,
    columnLetters_sideRight, List.nil_append, List.append_assoc, ← List.flatMap_append,
    List.take_append_drop, hall]

/-- **The braid of the grid with the downward axis.** -/
theorem markovEquiv_axisDiagram_false :
    MarkovEquiv ⟨m + 1, BraidGroup.mk (m + 1) (FreeGroup.mk
        ((axisWord (w.map fun a => (a.1, !a.2)) n).map fun a => (a.1, !a.2)))⟩
      ⟨(axisDiagram w hnm (crossings w) false).braidStrands,
        BraidGroup.mk _ (FreeGroup.mk (axisDiagram w hnm (crossings w) false).braidWord)⟩ := by
  set s := BraidGroup.σNat (m + 1) with hs
  have hA : ArtinFamily s m := artinFamily_σNat (m + 1)
  set v := ((w.map fun l => (l.1.val, l.2)).map (letterVal (m + 1))).prod with hv
  set D := halfTwist s (m - 1) with hD
  set J := descFrom s (m - 1) n with hJ
  set A := ascProd s n with hAdef
  set B := (descProd (fun i => s (i + n)) (m - n))⁻¹ with hB
  set C := ascProd (fun i => s (i + n)) (m - n) with hCdef
  set O := descProd s m with hO
  set O' := ascProd s m with hO'
  set F := descProd s n with hF
  set P := ((List.range n).map fun k => descProd (fun i => s (i + k)) (m - k)).prod *
    halfTwistDesc (fun i => s (i + n)) (m - n - 1) with hP
  have hword : BraidGroup.mk (m + 1) (FreeGroup.mk
      ((axisWord (w.map fun a => (a.1, !a.2)) n).map fun a => (a.1, !a.2))) =
        F⁻¹ * C * v * O'⁻¹ := by
    have hmap : ((axisWord (w.map fun a => (a.1, !a.2)) n).map fun a => (a.1, !a.2)).map
        (fun l => (l.1.val, l.2)) =
        (((axisWord (w.map fun a => (a.1, !a.2)) n).map fun l => (l.1.val, l.2))).map
          fun l => (l.1, !l.2) := by
      simp only [List.map_map, Function.comp_def]
    rw [mk_eq_prod_letterVal, hmap, val_axisWord, range_cut hnm]
    simp only [List.map_append, List.map_map, Function.comp_def, Bool.not_not, List.prod_append]
    congr 1
    · congr 1
      · congr 1
        · rw [hF, show descProd s n = descProd (fun i => s (i + 0)) n from rfl, hs, ← prod_invBlock]
          refine congrArg List.prod ?_
          rw [List.map_map]
          exact List.map_congr_left fun a ha => by simp [letterVal, List.mem_range.1 ha]
        · rw [hCdef, ascProd_eq_prod_map_range]
          exact congrArg List.prod (List.map_congr_left fun a _ => by
            simp [letterVal, hs, Nat.add_comm a n])
      · rw [hv, List.map_map]
        rfl
    · rw [← range_cut hnm, hO', ascProd_eq_prod_map_range, List.map_reverse,
        List.prod_reverse_noncomm, List.map_map]
      refine congrArg (fun l => (List.prod l)⁻¹) (List.map_congr_left fun a _ => ?_)
      simp [letterVal, hs]
  have hgrid : (⟨(axisDiagram w hnm (crossings w) false).braidStrands,
        BraidGroup.mk _ (FreeGroup.mk (axisDiagram w hnm (crossings w) false).braidWord)⟩ :
        (N : ℕ) × BraidGroup N) = ⟨m + 1, J⁻¹ * (D * v * P⁻¹)⟩ := by
    change (⟨_, BraidGroup.mk _ (FreeGroup.mk (finWord
      (axisDiagram w hnm (crossings w) false).braidStrands
      (axisDiagram w hnm (crossings w) false).braidLetters))⟩ : (N : ℕ) × BraidGroup N) = _
    rw [braidStrands_axisDiagram, braidLetters_axisDiagram_false, mk_finWord]
    congr 1
    simp only [List.map_append, List.prod_append, prod_twist, ← hv, ← hs, ← hD]
    congr 1
    · rw [hJ, ← prod_range_sub_eq_descFrom, List.prod_inv_reverse, List.map_map, List.map_map,
        ← List.map_reverse, show (List.range n).reverse = (List.range n).map (n - 1 - ·) by
          refine List.ext_getElem (by simp) fun i h1 h2 => ?_
          simp,
        List.map_map]
      refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
      have := List.mem_range.1 ha
      simp only [Function.comp_apply, letterVal, Bool.false_eq_true, if_false, hs]
      congr 2
      omega
    congr 1
    rw [List.flatMap_def, List.map_flatten, List.map_map, List.prod_flatten, List.map_map,
      show ((List.finRange m).reverse.map _) = (((List.range m).map fun k =>
        descProd (fun i => s (i + k)) (if k < n then m - k else m - 1 - k)).map
          Inv.inv).reverse from ?_, ← List.map_reverse, List.map_reverse, ← List.prod_inv_reverse]
    · rw [inv_inj, hP, range_cut hnm, List.map_append, List.prod_append, List.map_map]
      congr 1
      · exact congrArg List.prod (List.map_congr_left fun k hk => by
          rw [if_pos (List.mem_range.1 hk)])
      · rw [← prod_blocks_eq]
        refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
        simp only [Function.comp_apply, if_neg (show ¬ n + j < n by omega)]
        rw [show m - 1 - (n + j) = m - n - 1 - j by omega]
        simp only [add_assoc, Nat.add_comm j n]
    · rw [← List.map_coe_finRange_eq_range (n := m), List.map_map, List.map_map,
        ← List.map_reverse]
      refine List.map_congr_left fun k _ => ?_
      simp only [Function.comp_apply, hs, prod_invBlock]
  have hJP : J * P = D * O * (A * B) := by
    rw [hJ, hP, prod_long_blocks s hA hnm]
    congr 1
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · subst h0; simp [hD, hO, halfTwist, descProd]
    · obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      exact hA.halfTwist_succ_eq_mul_descProd le_rfl
  have hm : n + (m - n) = m := by omega
  have hOcut : O = B⁻¹ * F := by rw [hB, inv_inv, hO, hF, ← descProd_cut, hm]
  have hO'cut : O' = A * C := by rw [hO', hAdef, hCdef, ← ascProd_cut, hm]
  have hcomm : Commute (O * O') v := by
    refine Commute.list_prod_right _ _ fun x hx => ?_
    simp only [List.mem_map] at hx
    obtain ⟨p, ⟨l, -, rfl⟩, rfl⟩ := hx
    have hi : l.1.val + 1 < m := by have := l.1.isLt; omega
    have hgen : Commute (O * O') (s l.1.val) := by
      rw [Commute, SemiconjBy, mul_assoc, ← hA.mul_ascProd hi le_rfl, ← mul_assoc,
        hA.descProd_mul hi le_rfl, mul_assoc]
    cases h : l.2 <;> simp only [letterVal, Bool.false_eq_true, if_false, if_true, ← hs]
    · exact hgen.inv_right
    · exact hgen
  rw [hgrid, hword]
  refine Relation.EqvGen.rel _ _ (Or.inl ⟨F⁻¹ * C * (O * O')⁻¹ * D⁻¹ * J, ?_⟩)
  rw [show P = J⁻¹ * (D * O * (A * B)) by rw [← hJP, inv_mul_cancel_left]]
  refine congrArg _ ?_
  have e1 : v = O * O' * v * (O * O')⁻¹ := by rw [hcomm.eq, mul_inv_cancel_right]
  conv_lhs => rw [e1]
  rw [hOcut, hO'cut]
  group

end FloerLinks.GrigsbyNi
