/-
Empty embedded polygons on the torus of a grid diagram are empty rectangles.
-/
import Canon.Lemmas.FloerAnalysis.Grid.RectangleDiskCount

/-!
# Empty polygons on a grid are empty rectangles

An empty embedded bigon or square on the torus of a grid diagram is the chain of an empty
rectangle, and so it is a square.  Its vertices are the points of its two states that are not
common to both.  As it is connected and has no re-entrant corner, it contains no whole column and
no whole row of squares; so it misses the points common to the two states, and it has index one
(Manolescu, Ozsváth and Sarkar, proof of Theorem 1.1).

## Main results

* `Published3.HeegaardDiagram.exists_emptyRectB_of_isPolygonDomain`: the rectangle of a polygon.
-/

namespace Published3.HeegaardDiagram

open FloerAnalysis FloerAnalysis.Grid HeegaardFloer SymmetricProductSpace Set Metric

variable {n : ℕ} {D : Fin n × Fin n → ℤ}

/-- Closed arcs of one step that meet are equal or neighbours. -/
theorem eq_or_eq_prevCircle_of_gridAngle_eq (hn : n ≠ 0) {i k : Fin n} {s t : ℝ}
    (hs : s ∈ Icc (i : ℝ) (i + 1)) (ht : t ∈ Icc (k : ℝ) (k + 1))
    (h : gridAngle n s = gridAngle n t) : i = k ∨ i = prevCircle k ∨ k = prevCircle i := by
  obtain ⟨m, hm⟩ := (gridAngle_eq_iff hn).1 h
  have h1 : ((i : ℕ) : ℤ) ≤ (k : ℕ) + 1 + m * n := by
    have : ((i : ℕ) : ℝ) ≤ (k : ℕ) + 1 + m * n := by linarith [hs.1, ht.2]
    exact_mod_cast this
  have h2 : ((k : ℕ) : ℤ) + m * n ≤ (i : ℕ) + 1 := by
    have : ((k : ℕ) : ℝ) + m * n ≤ (i : ℕ) + 1 := by linarith [hs.2, ht.1]
    exact_mod_cast this
  have hi := i.2
  have hk := k.2
  have hm1 : m < 2 := by nlinarith
  have hm2 : -2 < m := by nlinarith
  have hpi := coe_prevCircle i
  have hpk := coe_prevCircle k
  simp only [Fin.ext_iff]
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  all_goals split_ifs at hpi hpk <;> omega

/-- A connected set on the circle that is covered by two families of arcs and meets both families
meets two arcs, one of each, that are equal or neighbours. -/
theorem exists_neighbours (hn : n ≠ 0) {K : Set Circle} (hK : IsPreconnected K)
    {P Q : Fin n → Prop}
    (hcover : ∀ u ∈ K, ∃ i, (P i ∨ Q i) ∧ u ∈ gridAngle n '' Icc (i : ℝ) (i + 1))
    (hP : ∃ i, P i ∧ (K ∩ gridAngle n '' Icc (i : ℝ) (i + 1)).Nonempty)
    (hQ : ∃ i, Q i ∧ (K ∩ gridAngle n '' Icc (i : ℝ) (i + 1)).Nonempty) :
    ∃ i k, P i ∧ Q k ∧ (i = k ∨ i = prevCircle k ∨ k = prevCircle i) := by
  have hclosed : ∀ R : Fin n → Prop,
      IsClosed (⋃ i ∈ {i | R i}, gridAngle n '' Icc (i : ℝ) (i + 1)) := fun R =>
    (Set.toFinite _).isClosed_biUnion fun i _ =>
      (isCompact_Icc.image continuous_gridAngle).isClosed
  obtain ⟨i, hi, u, hu, hui⟩ := hP
  obtain ⟨k, hk, v, hv, hvk⟩ := hQ
  obtain ⟨w, -, hwP, hwQ⟩ := isPreconnected_closed_iff.1 hK _ _ (hclosed P) (hclosed Q)
    (fun u hu => by
      obtain ⟨i, hi | hi, hui⟩ := hcover u hu
      · exact Or.inl (mem_biUnion hi hui)
      · exact Or.inr (mem_biUnion hi hui))
    ⟨u, hu, mem_biUnion hi hui⟩ ⟨v, hv, mem_biUnion hk hvk⟩
  obtain ⟨i', hi', s, hs, rfl⟩ := mem_iUnion₂.1 hwP
  obtain ⟨k', hk', t, ht, hts⟩ := mem_iUnion₂.1 hwQ
  exact ⟨i', k', hi', hk', eq_or_eq_prevCircle_of_gridAngle_eq hn hs ht hts.symm⟩

/-- Let a chain with values zero and one have a corner but no re-entrant one, and let its columns
form a connected set on the circle.  Then none of its columns is full. -/
theorem exists_column_eq_zero (hn : n ≠ 0) (h01 : ∀ p, D p = 0 ∨ D p = 1)
    (h3 : ∀ i j, cellSum D i j ≠ 3) (h1 : ∃ i j, cellSum D i j = 1) {K : Set Circle}
    (hK : IsPreconnected K)
    (hcover : ∀ u ∈ K, ∃ i j, D (i, j) = 1 ∧ u ∈ gridAngle n '' Icc (i : ℝ) (i + 1))
    (hmem : ∀ i j, D (i, j) = 1 → gridAngle n ((i : ℝ) + 1 / 2) ∈ K) (i : Fin n) :
    ∃ j, D (i, j) = 0 := by
  by_contra! hi
  have hfull : ∀ j, D (i, j) = 1 := fun j => (h01 (i, j)).resolve_left (hi j)
  have harc : ∀ k j, D (k, j) = 1 →
      (K ∩ gridAngle n '' Icc (k : ℝ) (k + 1)).Nonempty := fun k j hkj =>
    ⟨_, hmem k j hkj, _, ⟨by linarith, by linarith⟩, rfl⟩
  by_cases hQ : ∃ k, (∃ j, D (k, j) = 1) ∧ ∃ j, D (k, j) = 0
  · obtain ⟨k, ⟨j, hj⟩, hk⟩ := hQ
    obtain ⟨a, b, ha, ⟨⟨j₁, hj₁⟩, j₀, hj₀⟩, hab⟩ := exists_neighbours hn hK
      (P := fun k => ∀ j, D (k, j) = 1) (Q := fun k => (∃ j, D (k, j) = 1) ∧ ∃ j, D (k, j) = 0)
      (fun u hu => by
        obtain ⟨k, j, hkj, huk⟩ := hcover u hu
        by_cases hk : ∃ j, D (k, j) = 0
        · exact ⟨k, Or.inr ⟨⟨j, hkj⟩, hk⟩, huk⟩
        · exact ⟨k, Or.inl fun j => (h01 (k, j)).resolve_left fun h => hk ⟨j, h⟩, huk⟩)
      ⟨i, hfull, harc i i (hfull i)⟩ ⟨k, ⟨⟨j, hj⟩, hk⟩, harc k j hj⟩
    obtain ⟨l, hl⟩ : ∃ l, D (b, l) ≠ D (b, prevCircle l) := by
      by_contra! hl
      have := eq_of_eq_prevCircle (f := fun l => D (b, l)) hl j₁ j₀
      simp only [hj₁, hj₀] at this
      exact one_ne_zero this
    have hsum : D (b, l) + D (b, prevCircle l) = 1 := by
      rcases h01 (b, l) with h | h <;> rcases h01 (b, prevCircle l) with h' | h' <;>
        rw [h, h'] at hl ⊢ <;> simp_all
    rcases hab with rfl | rfl | rfl
    · exact one_ne_zero ((ha j₀).symm.trans hj₀)
    · exact h3 b l (by rw [cellSum, ha, ha]; linarith)
    · exact h3 a l (by rw [cellSum, ha, ha]; linarith)
  · push Not at hQ
    obtain ⟨a, b, hab⟩ := h1
    have hconst : ∀ k, D (k, b) = D (k, prevCircle b) := fun k => by
      rcases h01 (k, b) with h | h <;> rcases h01 (k, prevCircle b) with h' | h'
      · rw [h, h']
      · exact absurd h (hQ k ⟨_, h'⟩ _)
      · exact absurd h' (hQ k ⟨_, h⟩ _)
      · rw [h, h']
    rw [cellSum, ← hconst a, ← hconst (prevCircle a)] at hab
    omega

/-- A chain with values zero and one that has no full row and no full column, and no corner on
the two circles of a lattice point, is constant around this point. -/
theorem cellSum_eq_zero_or_four (h01 : ∀ p, D p = 0 ∨ D p = 1) (hcol : ∀ i, ∃ j, D (i, j) = 0)
    (hrow : ∀ j, ∃ i, D (i, j) = 0) {i j : Fin n} (hi : ∀ k, cornerDiff D i k = 0)
    (hj : ∀ k, cornerDiff D k j = 0) : cellSum D i j = 0 ∨ cellSum D i j = 4 := by
  have h1 : D (i, j) = D (prevCircle i, j) := by
    have hc := fun k => eq_of_eq_prevCircle (f := fun k => D (i, k) - D (prevCircle i, k))
      (fun k => by have := hi k; simp only [cornerDiff] at this; linarith) k j
    obtain ⟨a, ha⟩ := hcol i
    obtain ⟨b, hb⟩ := hcol (prevCircle i)
    have ha' := hc a
    have hb' := hc b
    simp only [ha, hb] at ha' hb'
    have := h01 (prevCircle i, a)
    have := h01 (i, b)
    have := h01 (i, j)
    have := h01 (prevCircle i, j)
    omega
  have h2 : D (i, j) = D (i, prevCircle j) := by
    have hc := fun k => eq_of_eq_prevCircle (f := fun k => D (k, j) - D (k, prevCircle j))
      (fun k => by have := hj k; simp only [cornerDiff] at this; linarith) k i
    obtain ⟨a, ha⟩ := hrow j
    obtain ⟨b, hb⟩ := hrow (prevCircle j)
    have ha' := hc a
    have hb' := hc b
    simp only [ha, hb] at ha' hb'
    have := h01 (a, prevCircle j)
    have := h01 (b, j)
    have := h01 (i, j)
    have := h01 (i, prevCircle j)
    omega
  have h3 := hi j
  have h4 := h01 (i, j)
  simp only [cornerDiff, cellSum] at h3 ⊢
  omega

/-- A lattice point all of whose four squares have value one is interior to the closure of the
squares of value one. -/
theorem gridPoint_mem_interior {f : AngleTorus → ℤ}
    (hf : ∀ a b, ∀ q ∈ openSquare n a b, f q = cellValue n f (a, b)) (i j : Fin n)
    (h : ∀ e, cellValue n f (sideSquare i j e) = 1) :
    gridPoint n (i, j) ∈ interior
      (closure {q ∈ offCurves (range ∘ horizontal n) (range ∘ vertical n) | f q = 1}) := by
  have hn : n ≠ 0 := fun e => (e ▸ i).elim0
  refine mem_interior.2 ⟨gridPoint n '' ball ((i : ℝ), (j : ℝ)) 1, ?_,
    isOpenMap_gridPoint hn _ isOpen_ball, mem_image_of_mem _ (mem_ball_self one_pos)⟩
  have hd : Dense ({(i : ℝ)}ᶜ ×ˢ {(j : ℝ)}ᶜ) :=
    (dense_compl_singleton (i : ℝ)).prod (dense_compl_singleton (j : ℝ))
  refine (image_mono (hd.open_subset_closure_inter isOpen_ball)).trans
    ((image_closure_subset_closure_image continuous_gridPoint).trans (closure_mono ?_))
  rintro _ ⟨⟨s, t⟩, ⟨hst, hs, ht⟩, rfl⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hst
  have hm := gridPoint_mem_sideSquare hn i j (sub_ne_zero.2 hs) hst.1 (sub_ne_zero.2 ht) hst.2
  rw [add_sub_cancel, add_sub_cancel] at hm
  exact ⟨openSquare_subset_offCurves _ _ hm, (hf _ _ _ hm).trans (h _)⟩

/-- The lattice points with cell sum one are the points of one of two states alone, for a chain
with the corners from one to the other that has no re-entrant corner. -/
theorem cellSum_eq_one_iff {x y : Grid.State n} (h01 : ∀ p, D p = 0 ∨ D p = 1)
    (h3 : ∀ i j, cellSum D i j ≠ 3) (hD : ∀ i j, cornerDiff D i j = stateDiff x y i j)
    (i j : Fin n) : cellSum D i j = 1 ↔ x i ≠ y i ∧ (x i = j ∨ y i = j) := by
  have h : cellSum D i j = 1 ↔ stateDiff x y i j ≠ 0 := by
    have hb : -1 ≤ stateDiff x y i j ∧ stateDiff x y i j ≤ 1 := by
      rw [stateDiff]
      split_ifs <;> simp
    have h3' := h3 i j
    have := h01 (i, j)
    have := h01 (prevCircle i, j)
    have := h01 (i, prevCircle j)
    have := h01 (prevCircle i, prevCircle j)
    rw [← hD] at hb ⊢
    simp only [cellSum, cornerDiff] at h3' hb ⊢
    omega
  rw [h, stateDiff]
  by_cases hx : x i = j
  · subst hx
    by_cases hy : x i = y i
    · simp [← hy]
    · simp [hy, Ne.symm hy]
  · by_cases hy : y i = j
    · subst hy
      simp [hx]
    · simp [hx, hy]

/-- When the squares of value one have a connected closure, and a corner but no re-entrant one,
they contain no full column and no full row. -/
theorem exists_cellValue_eq_zero (hn : n ≠ 0) {f : AngleTorus → ℤ}
    (hf : ∀ a b, ∀ q ∈ openSquare n a b, f q = cellValue n f (a, b))
    (h01 : ∀ p, cellValue n f p = 0 ∨ cellValue n f p = 1)
    (h3 : ∀ i j, cellSum (cellValue n f) i j ≠ 3) (h1 : ∃ i j, cellSum (cellValue n f) i j = 1)
    (hK : IsPreconnected
      (closure {p ∈ offCurves (range ∘ horizontal n) (range ∘ vertical n) | f p = 1})) :
    (∀ i, ∃ j, cellValue n f (i, j) = 0) ∧ ∀ j, ∃ i, cellValue n f (i, j) = 0 := by
  have hcover : closure {p ∈ offCurves (range ∘ horizontal n) (range ∘ vertical n) | f p = 1} ⊆
      ⋃ q ∈ {q : Fin n × Fin n | cellValue n f q = 1},
        gridPoint n '' (Icc (q.1 : ℝ) (q.1 + 1) ×ˢ Icc (q.2 : ℝ) (q.2 + 1)) := by
    refine closure_minimal (fun p hp => ?_) ((toFinite _).isClosed_biUnion fun q _ =>
      ((isCompact_Icc.prod isCompact_Icc).image continuous_gridPoint).isClosed)
    obtain ⟨i, j, hij⟩ := exists_mem_openSquare hn hp.1
    exact mem_biUnion (x := (i, j)) ((hf i j p hij).symm.trans hp.2)
      (image_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hij)
  have hmem : ∀ i j, cellValue n f (i, j) = 1 → squareCentre n i j ∈
      closure {p ∈ offCurves (range ∘ horizontal n) (range ∘ vertical n) | f p = 1} :=
    fun i j hij => subset_closure ⟨squareCentre_notMem i j, hij⟩
  have hswap : ∀ i j, cellSum (cellValue n f ∘ Prod.swap) i j = cellSum (cellValue n f) j i :=
    fun i j => by
      simp only [cellSum, Function.comp_apply, Prod.swap_prod_mk]
      ring
  obtain ⟨a, b, hab⟩ := h1
  refine ⟨exists_column_eq_zero hn h01 h3 ⟨a, b, hab⟩
    (hK.image _ AngleTorus.continuous_fst.continuousOn) ?_ fun i j hij => ⟨_, hmem i j hij, rfl⟩,
    exists_column_eq_zero (D := cellValue n f ∘ Prod.swap) hn (fun p => h01 p.swap)
      (fun i j => (hswap i j).trans_ne (h3 j i)) ⟨b, a, (hswap b a).trans hab⟩
      (hK.image _ AngleTorus.continuous_snd.continuousOn) ?_
      fun i j hij => ⟨_, hmem j i hij, rfl⟩⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨⟨i, j⟩, hij, ⟨s, t⟩, hst, rfl⟩ := mem_iUnion₂.1 (hcover hp)
    exact ⟨i, j, hij, s, hst.1, rfl⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨⟨i, j⟩, hij, ⟨s, t⟩, hst, rfl⟩ := mem_iUnion₂.1 (hcover hp)
    exact ⟨j, i, hij, t, hst.2, rfl⟩

/-- **Empty embedded bigons and squares on a grid are empty rectangles.**  A polygon domain with
two or four vertices between two grid states has four, and its values on the squares are the
chain of an empty rectangle between these states. -/
theorem exists_emptyRectB_of_isPolygonDomain {m : ℕ} (hm : m = 1 ∨ m = 2) {x y : Grid.State n}
    {f : AngleTorus → ℤ}
    (h : IsPolygonDomain (range ∘ horizontal n) (range ∘ vertical n) m
      (mk (stateTuple n x)) (mk (stateTuple n y)) f) :
    m = 2 ∧ ∃ r : Grid.EmptyRectB n, r.src = x ∧ r.tgt = y ∧ r.rect.chain = cellValue n f := by
  obtain ⟨⟨φ, hφ⟩, hval, ⟨e⟩, hcard, h3, hint⟩ := h
  have hsq := eq_cellValue_of_isDomain hφ
  have h01 : ∀ p, cellValue n f p = 0 ∨ cellValue n f p = 1 := fun p =>
    hval _ (squareCentre_notMem p.1 p.2)
  have hcross : ∀ i j : Fin n, IsCrossing (range ∘ horizontal n) (range ∘ vertical n)
      (gridPoint n (i, j)) := fun i j => isCrossing_iff.2 ⟨i, j, rfl⟩
  -- there are several lattice points
  have hn : 2 ≤ n := by
    by_contra! hn
    have hs : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by omega)
    have h1 := encard_le_one_iff.2 fun p q (hp : p ∈ {p | IsCrossing (range ∘ horizontal n)
        (range ∘ vertical n) p ∧ pointMeasureAt (range ∘ horizontal n) (range ∘ vertical n) f p =
          1 / 4}) hq => by
      obtain ⟨i, j, rfl⟩ := isCrossing_iff.1 hp.1
      obtain ⟨i', j', rfl⟩ := isCrossing_iff.1 hq.1
      rw [Subsingleton.elim i i', Subsingleton.elim j j']
    rw [hcard] at h1
    have : 2 * m ≤ 1 := by exact_mod_cast h1
    omega
  have hpm : ∀ i j : Fin n, pointMeasureAt (range ∘ horizontal n) (range ∘ vertical n) f
      (gridPoint n (i, j)) = (cellSum (cellValue n f) i j : ℚ) / 4 :=
    pointMeasureAt_gridPoint hn hsq
  have h3' : ∀ i j, cellSum (cellValue n f) i j ≠ 3 := fun i j h =>
    h3 _ (hcross i j) (by rw [hpm, h]; norm_num)
  -- the vertices of the polygon
  set N := Finset.univ.filter fun q : Fin n × Fin n => cellSum (cellValue n f) q.1 q.2 = 1 with hN
  have hmemN : ∀ {i j}, (i, j) ∈ N ↔ x i ≠ y i ∧ (x i = j ∨ y i = j) := fun {i j} => by
    rw [hN, Finset.mem_filter, ← cellSum_eq_one_iff h01 h3' (cornerDiff_cellValue_eq hφ)]
    simp
  have hnum : N.card = 2 * m := by
    have hset : {p | IsCrossing (range ∘ horizontal n) (range ∘ vertical n) p ∧
        pointMeasureAt (range ∘ horizontal n) (range ∘ vertical n) f p = 1 / 4} =
        (fun q : Fin n × Fin n => gridPoint n (q.1, q.2)) '' N := by
      ext p
      constructor
      · rintro ⟨hp, hp'⟩
        obtain ⟨i, j, rfl⟩ := isCrossing_iff.1 hp
        rw [hpm] at hp'
        refine ⟨(i, j), Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩), rfl⟩
        have : (cellSum (cellValue n f) i j : ℚ) = 1 := by linarith
        exact_mod_cast this
      · rintro ⟨⟨i, j⟩, hq, rfl⟩
        exact ⟨hcross i j, by rw [hpm, (Finset.mem_filter.1 (Finset.mem_coe.1 hq)).2]; norm_num⟩
    rw [hset, Function.Injective.encard_image fun q q' h =>
      Prod.ext (gridPoint_natCast_inj h).1 (gridPoint_natCast_inj h).2,
      encard_coe_eq_coe_finsetCard] at hcard
    exact_mod_cast hcard
  obtain ⟨⟨a, b⟩, hab⟩ : N.Nonempty := Finset.card_pos.1 (by omega)
  -- no column and no row is full
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  obtain ⟨hcol, hrow⟩ := exists_cellValue_eq_zero (by omega) hsq h01 h3'
    ⟨a, b, (Finset.mem_filter.1 hab).2⟩ (isPreconnected_iff_preconnectedSpace.2
      (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous))
  -- the polygon misses the common points of the two states
  have h0 : ∀ i, x i = y i → cellSum (cellValue n f) i (x i) = 0 := by
    intro i hi
    refine (cellSum_eq_zero_or_four h01 hcol hrow (fun k => ?_) fun k => ?_).resolve_right
      fun h4 => ?_
    · rw [cornerDiff_cellValue_eq hφ, stateDiff, hi, sub_self]
    · rw [cornerDiff_cellValue_eq hφ, stateDiff]
      have : x k = x i ↔ y k = x i := by
        rw [x.injective.eq_iff, hi, y.injective.eq_iff]
      simp only [this, sub_self]
    · refine hint (gridPoint n (i, x i)) (Or.inl ?_) (gridPoint_mem_interior hsq i (x i) ?_)
      · rw [points_mk]
        exact Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨i, rfl⟩)
      · have := h01 (i, x i)
        have := h01 (prevCircle i, x i)
        have := h01 (i, prevCircle (x i))
        have := h01 (prevCircle i, prevCircle (x i))
        rw [cellSum] at h4
        rintro ⟨_ | _, _ | _⟩ <;> simp only [sideSquare, if_true, if_false, Bool.false_eq_true] <;>
          omega
  have hsum : pointSum (cellValue n f) x + pointSum (cellValue n f) y = (2 * m : ℕ) := by
    have hone := cellSum_eq_one_iff h01 h3' (cornerDiff_cellValue_eq hφ)
    rw [← hnum, hN, Finset.card_filter, Fintype.sum_prod_type, pointSum, pointSum,
      ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : x i = y i
    · rw [← hi, h0 i hi, add_zero]
      exact (Finset.sum_eq_zero fun j _ => if_neg fun h => ((hone i j).1 h).1 hi).symm
    · have h1 := (hone i (x i)).2 ⟨hi, Or.inl rfl⟩
      have h2 := (hone i (y i)).2 ⟨hi, Or.inr rfl⟩
      rw [h1, h2, Fintype.sum_eq_add _ _ hi, if_pos h1, if_pos h2]
      exact fun j hj => if_neg fun h => ((hone i j).1 h).2.elim (fun e => hj.1 e.symm)
        fun e => hj.2 e.symm
  -- two states do not differ in one column alone
  have hm2 : m = 2 := by
    refine hm.resolve_left fun hm1 => ?_
    have ha := (hmemN.1 hab).1
    have hc : x (x.symm (y a)) = y a := x.apply_symm_apply _
    have hca : a ≠ x.symm (y a) := fun h => ha ((congrArg x h).trans hc)
    have := Finset.two_lt_card.2 ⟨(a, x a), hmemN.2 ⟨ha, Or.inl rfl⟩, (a, y a),
      hmemN.2 ⟨ha, Or.inr rfl⟩, (x.symm (y a), y a),
      hmemN.2 ⟨fun h => hca (y.injective (hc.symm.trans h)), Or.inl hc⟩,
      fun h => ha (congrArg Prod.snd h), fun h => hca (congrArg Prod.fst h),
      fun h => hca (congrArg Prod.fst h)⟩
    omega
  subst hm2
  obtain ⟨r, hr, -⟩ := existsUnique_emptyRectB_chain_eq (cornerDiff_cellValue_eq hφ)
    (fun p => by have := h01 p; omega) hsum
  exact ⟨rfl, r, hr⟩

end Published3.HeegaardDiagram
