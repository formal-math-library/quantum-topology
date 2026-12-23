/-
Lemmas only: the forest of a paired chain leaves no cycle of dual arrows.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.BlockAcyclic
import Canon.Lemmas.FloerLinks.Detection.Forest.EndCells
import Canon.Lemmas.FloerLinks.Detection.Forest.VertexRing

/-!
# No cycle after the forest of a paired chain

Between two subdivided squares a cycle of dual arrows can pass only at the ends of a side, the
cells further inside being on none, and from such a cell it goes on round the same coarse vertex.
So it is a ring round a coarse vertex or stays within one subdivided square, and neither exists:
after the forest of a paired chain the dual arrows have no cycle
(`FloerLinks.Detection.DoorCharts.pairedForest_acyclic`).
-/

open Grid.Cubical Relation

namespace FloerLinks.Detection

/-- A side of a cell has an inner end or is the outer side of the cell at the border. -/
theorem inner_or_eq_borderCell {k : ℕ} (hk : 2 ≤ k) {c : ℕ × ℕ} (hc : c.1 < k ∧ c.2 < k)
    (d : CellSide) :
    IsInnerPoint k (cellRound c d 0) ∨ IsInnerPoint k (cellRound c d 1) ∨
      ∃ x < k, c = borderCell k d x := by
  obtain ⟨i, j⟩ := c
  obtain ⟨hi, hj⟩ : i < k ∧ j < k := hc
  by_contra hn
  push Not at hn
  obtain ⟨h₀, h₁, hno⟩ := hn
  have key : ∀ x, x = i ∨ x = j → (i, j) ≠ borderCell k d x := fun x hx => hno x (by omega)
  have k₁ := key i (.inl rfl)
  have k₂ := key j (.inr rfl)
  cases d <;> simp [cellRound, IsInnerPoint, borderCell] at h₀ h₁ k₁ k₂ <;> omega

/-- A side of a cell at a corner contains the corner or leads to a cell next to one. -/
theorem corner_mem_or_next {k : ℕ} (hk : 3 ≤ k) {c p : ℕ × ℕ} (hc : c.1 < k ∧ c.2 < k)
    (hp : (p.1 = 0 ∨ p.1 = k) ∧ (p.2 = 0 ∨ p.2 = k)) (hcp : IsCellCorner c p) (d : CellSide) :
    p = cellRound c d 0 ∨ p = cellRound c d 1 ∨
      ((IsInnerPoint k (cellRound c d 0) ∨ IsInnerPoint k (cellRound c d 1)) ∧
        ∃ s x, (x = 1 ∨ x + 2 = k) ∧ cellAcross c d = borderCell k s x) := by
  refine or_iff_not_imp_left.2 fun n₀ => or_iff_not_imp_left.2 fun n₁ => ⟨?_, ?_⟩
  · obtain ⟨i, j⟩ := c
    obtain ⟨u, w⟩ := p
    cases d <;> simp [cellRound, IsInnerPoint, IsCellCorner, Prod.ext_iff] at * <;> omega
  have key : ((cellAcross c d).1 = 0 ∨ (cellAcross c d).1 + 1 = k) ∧
        ((cellAcross c d).2 = 1 ∨ (cellAcross c d).2 + 2 = k) ∨
      ((cellAcross c d).2 = 0 ∨ (cellAcross c d).2 + 1 = k) ∧
        ((cellAcross c d).1 = 1 ∨ (cellAcross c d).1 + 2 = k) := by
    obtain ⟨i, j⟩ := c
    obtain ⟨u, w⟩ := p
    cases d <;> simp [cellRound, cellAcross, IsCellCorner, Prod.ext_iff] at * <;> omega
  generalize cellAcross c d = q at key
  obtain ⟨i, j⟩ := q
  rcases key with ⟨h₁ | h₁, h₂⟩ | ⟨h₁ | h₁, h₂⟩ <;> simp only at h₁ h₂
  exacts [⟨.left, j, h₂, by simp [borderCell, h₁]⟩,
    ⟨.right, j, h₂, by simp [borderCell, show i = k - 1 by omega]⟩,
    ⟨.bottom, i, h₂, by simp [borderCell, h₁]⟩,
    ⟨.top, i, h₂, by simp [borderCell, show j = k - 1 by omega]⟩]

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {k : ℕ} {sq : ι → Square} {a : TongueState ι}

open Classical in
/-- At every edge of a sampled chain are three squares at most. -/
theorem IsSampledChain.card_le_three (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev)
    (u v : Vertex) : (Finset.univ.filter fun t => (sq t).boundary u v ≠ 0).card ≤ 3 := by
  have key : ∀ t r r', (∀ e, edgeSign sq a.τ e u v ≠ 0 → e = r ∨ e = r' ∨ e = t) →
      (Finset.univ.filter fun t => (sq t).boundary u v ≠ 0).card ≤ 3 := fun t r r' hall =>
    (Finset.card_le_card (t := {r, r', t}) fun e he => by
      simpa using hall e ((edgeSign_ne_zero_iff _ _ _ _).2 (Finset.mem_filter.1 he).2)).trans
      Finset.card_le_three
  by_cases hex : ∃ t, edgeSign sq a.τ t u v ≠ 0
  swap
  · push Not at hex
    rw [Finset.filter_eq_empty_iff.2 fun t _ =>
      not_not.2 (not_not.1 (mt (edgeSign_ne_zero_iff a.τ t u v).2 (not_not.2 (hex t))))]
    simp
  obtain ⟨t, ht⟩ := hex
  by_cases hc : curveChain a.S a.next u v = 0
  · obtain ⟨r, r', -, -, -, hothers⟩ := h.edges u v t hc ht
    by_cases hthird : ∃ e, edgeSign sq a.τ e u v ≠ 0 ∧ e ≠ r ∧ e ≠ r'
    · obtain ⟨e, he, h₁, h₂⟩ := hthird
      exact key e r r' (hothers e he h₁ h₂).2
    · push Not at hthird
      exact key r r r' fun e he => or_iff_not_imp_left.2 fun h₁ => .inl (hthird e he h₁)
  · obtain ⟨t₀, t₁, -, -, -, -, hall⟩ := h.knot u v hc
    exact key t₀ t₀ t₁ fun e he => (hall e he).imp_right .inl

variable {hS : IsCurve a.S a.next} {P : TonguePlan a.S a.next sq a.τ}

namespace DoorCharts

variable {C : DoorCharts k sq a hS P} {M : VertexPairing a.S sq a.τ} {hk : 13 ≤ k}
  {hodd : k % 2 = 1} {h : IsSampledChain lo hi a.S a.next sq a.τ a.lev}
  {b : TongueState (ι × Fin k × Fin k)} {x y : ι × Fin k × Fin k} {u v z : Vertex}

omit [Fintype ι] in
/-- A coarse vertex at a refined square is a corner of the array. -/
theorem exists_corner_of_scaled (C : DoorCharts k sq a hS P) (hx : scaled k z ∈
    squareVertices (refinedSquare k sq x)) :
    ∃ c p, c.1 < k ∧ c.2 < k ∧ (C.patch x.1).cell c = x ∧ IsCellCorner c p ∧
      ((p.1 = 0 ∨ p.1 = k) ∧ (p.2 = 0 ∨ p.2 = k)) ∧ (C.patch x.1).point p = scaled k z := by
  obtain ⟨c, h₁, h₂, hcell⟩ := (C.chart x.1).exists_cell x rfl
  obtain ⟨w, hw⟩ := exists_boundary_ne_zero (mem_squareVertices_of_scaled_mem hx)
  obtain ⟨e, he⟩ :=
    (C.chart x.1).exists_side z w ((edgeSign_ne_zero_iff a.τ x.1 z w).2 hw)
  obtain ⟨m, hm, hpt⟩ : ∃ m, (m = 0 ∨ m = k) ∧
      (C.patch x.1).point (borderPoint k e m) = scaled k z := by
    rcases he with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [⟨0, .inl rfl, by rw [(C.chart x.1).point e 0 (Nat.zero_le k), edgePoint_zero]⟩,
      ⟨k, .inr rfl, by rw [(C.chart x.1).point e k le_rfl, edgePoint_self]⟩]
  refine ⟨c, _, h₁, h₂, hcell, (C.patch x.1).isCellCorner_of_mem ⟨h₁, h₂⟩
    (borderPoint_le (e := e) (m := m) (by omega)) ?_, ?_, hpt⟩
  · rwa [hcell, hpt]
  · cases e <;> simp [borderPoint, hm]

open Classical in
/-- **A cycle goes on round the coarse vertex.** -/
theorem eq_scaled_of_isArrowEdge
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hxc : IsOnCycle (refinedSquare k sq) b x) (hyc : IsOnCycle (refinedSquare k sq) b y)
    (he : IsArrowEdge (refinedSquare k sq) b x y u v)
    (hz : scaled k z ∈ squareVertices (refinedSquare k sq x)) :
    u = scaled k z ∨ v = scaled k z := by
  obtain ⟨c, p, h₁, h₂, hcell, hcp, hp, hpt⟩ := C.exists_corner_of_scaled hz
  set Q := C.patch x.1
  rw [← hcell] at he hxc
  obtain ⟨d, hd⟩ := Q.exists_side_of_boundary_ne_zero ⟨h₁, h₂⟩ he.boundary_ne_zero.1
  rcases corner_mem_or_next (show 3 ≤ k by omega) ⟨h₁, h₂⟩ hp hcp d with
    e₀ | e₀ | ⟨hin, s, m, hm, hacross⟩
  · rw [← hpt, e₀]
    exact hd.imp (fun e => e.1) fun e => e.2
  · rw [← hpt, e₀]
    exact (hd.imp (fun e => e.2) fun e => e.1).symm
  · have hdead := Q.isDeadSide_of_inner (b := b) ⟨h₁, h₂⟩ hin
      (by rw [hacross]; exact not_isOnCycle_endCell hb hm)
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [absurd hyc (hdead y he hxc), absurd hyc (hdead.comm y he hxc)]

open Classical in
/-- **A cycle leaves a subdivided square at a coarse vertex.** -/
theorem exists_scaled_of_isArrowEdge
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (hxc : IsOnCycle (refinedSquare k sq) b x) (hne : x.1 ≠ y.1)
    (he : IsArrowEdge (refinedSquare k sq) b x y u v) :
    ∃ z, u = scaled k z ∨ v = scaled k z := by
  obtain ⟨c, h₁, h₂, hcell⟩ := (C.chart x.1).exists_cell x rfl
  set Q := C.patch x.1
  rw [← hcell] at he hxc
  obtain ⟨d, hd⟩ := Q.exists_side_of_boundary_ne_zero ⟨h₁, h₂⟩ he.boundary_ne_zero.1
  have hyb : (refinedSquare k sq y).boundary (Q.point (cellRound c d 0))
      (Q.point (cellRound c d 1)) ≠ 0 := by
    have := he.boundary_ne_zero.2
    rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · rw [boundary_swap]
      exact neg_ne_zero.2 this
  have houter : ¬(IsInnerPoint k (cellRound c d 0) ∨ IsInnerPoint k (cellRound c d 1)) :=
    fun hin => hne (by
      rcases Q.eq_or_eq_of_side ⟨h₁, h₂⟩ hin hyb with rfl | ⟨rfl, -, -⟩ <;>
        exact ((C.chart x.1).fst_cell _).symm)
  rcases inner_or_eq_borderCell (show 2 ≤ k by omega) (c := c) ⟨h₁, h₂⟩ d with
    hin | hin | ⟨m, hm, rfl⟩
  · exact absurd (.inl hin) houter
  · exact absurd (.inr hin) houter
  have hend : m = 0 ∨ m + 1 = k := by
    by_contra hno
    by_cases hm₁ : m = 1 ∨ m + 2 = k
    · exact not_isOnCycle_endCell hb hm₁ hxc
    · exact not_isOnCycle_borderCell hb (by omega) (by omega) hxc
  obtain ⟨z, hz⟩ : ∃ z, Q.point (cellRound (borderCell k d m) d 0) = scaled k z ∨
      Q.point (cellRound (borderCell k d m) d 1) = scaled k z := by
    rcases hend with rfl | hend
    · refine ⟨C.lower x.1 d, ?_⟩
      rcases C.point_cellRound_borderCell (t := x.1) (e := d) hm with ⟨p₀, -⟩ | ⟨-, p₁⟩
      exacts [.inl (p₀.trans (edgePoint_zero ..)), .inr (p₁.trans (edgePoint_zero ..))]
    · refine ⟨C.upper x.1 d, ?_⟩
      rcases C.point_cellRound_borderCell (t := x.1) (e := d) hm with ⟨-, p₁⟩ | ⟨p₀, -⟩
      exacts [.inr (by rw [p₁, hend, edgePoint_self]), .inl (by rw [p₀, hend, edgePoint_self])]
  rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  exacts [⟨z, hz⟩, ⟨z, hz.symm⟩]

open Classical in
/-- **After the forest of a paired chain the dual arrows have no cycle.** -/
theorem pairedForest_acyclic
    (hb : (C.pairedForest M hk hodd h).IsReached (C.pairedForest M hk hodd h).pushed b)
    (x : ι × Fin k × Fin k) :
    ¬TransGen (IsDualArrow b.S b.next (refinedSquare k sq) b.τ b.lev) x x := by
  intro hcyc
  set R := refinedSquare k sq
  obtain ⟨N, c, hN, -, hper, hstep⟩ := exists_periodic_of_transGen hcyc
  have htrans : ∀ {r : ι × Fin k × Fin k → ι × Fin k × Fin k → Prop} (i : ℕ),
      (∀ j, i ≤ j → r (c j) (c (j + 1))) → TransGen r (c i) (c i) := fun {r} i hr => by
    have key : ∀ n, TransGen r (c i) (c (i + (n + 1))) := fun n => by
      induction n with
      | zero => exact .single (hr i le_rfl)
      | succ n ih => exact ih.tail (hr _ (by omega))
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    simpa only [hper] using key n
  have hoc : ∀ i, IsOnCycle R b (c i) := fun i => htrans i fun j _ => hstep j
  by_cases hblock : ∀ i, (c i).1 = (c (i + 1)).1
  · have hconst : ∀ i, (c i).1 = (c 0).1 := fun i => by
      induction i with
      | zero => rfl
      | succ i ih => rw [← hblock, ih]
    exact hb.not_transGen_in_square h.injective (show 0 < k by omega)
      (pairedForest_all hk hodd h) (c 0).1 (c 0)
      (htrans 0 fun j _ => ⟨hconst j, hconst (j + 1), hstep j⟩)
  push Not at hblock
  obtain ⟨i, hi⟩ := hblock
  obtain ⟨u, v, -, he, -⟩ := exists_isArrowEdge (hstep i)
  obtain ⟨z, hz⟩ := exists_scaled_of_isArrowEdge hb (hoc i) hi he
  have hends : ∀ {j u v}, IsArrowEdge R b (c j) (c (j + 1)) u v →
      (u = scaled k z ∨ v = scaled k z) → scaled k z ∈ squareVertices (R (c (j + 1))) :=
    fun {j u v} he hz => by
      have hbd := he.boundary_ne_zero.2
      rcases hz with rfl | rfl
      · exact mem_squareVertices_of_boundary_ne_zero hbd
      · exact mem_squareVertices_of_boundary_ne_zero (u := scaled k z) (v := u)
          (by rw [boundary_swap]; exact neg_ne_zero.2 hbd)
  have hall : ∀ n, scaled k z ∈ squareVertices (R (c (i + 1 + n))) := fun n => by
    induction n with
    | zero => exact hends he hz
    | succ n ih =>
      obtain ⟨u', v', -, he', -⟩ := exists_isArrowEdge (hstep (i + 1 + n))
      exact hends he' (eq_scaled_of_isArrowEdge hb (hoc _) (hoc _) he' ih)
  have hR := h.refined_of_odd hodd
  refine (hb.isReady (IsSampledChain.isReady hR)).not_ring_at
    (refinedSquare_injective (by omega) h.injective) (u := scaled k z)
    (fun u w => IsSampledChain.card_le_three (a := refinedState k a hS) hR u w)
    (fun o => hb.not_seesOneSign hR (pairedForest_all hk hodd h)
      (fun r hr w hw _ => ⟨r, hr, pairedForest_soleFree hk hodd h hr hw⟩) (hall 0) o)
    (c (i + 1)) (htrans (i + 1) fun j hj => ?_)
  obtain ⟨n, rfl⟩ : ∃ n, j = i + 1 + n := ⟨j - (i + 1), by omega⟩
  obtain ⟨u', v', hev, ⟨hc, hl, hlow, hne, hneg⟩, hone⟩ := exists_isArrowEdge (hstep (i + 1 + n))
  rw [hone] at hneg
  refine ⟨hl, ?_⟩
  rcases eq_scaled_of_isArrowEdge hb (hoc _) (hoc _) ⟨hc, hl, hlow, hne, by rw [hneg, hone]⟩
    (hall n) with rfl | rfl
  · exact ⟨v', hc, hlow, by rw [if_pos hev, hone], by rw [if_pos hev, hneg]⟩
  · have hpar : (scaled k z).level % 2 ≠ 0 := by
      have := (Square.side_of_boundary_ne_zero (R (c (i + 1 + n)))
        (right_ne_zero_of_mul (a := (b.τ _ : ℤ)) hne)).1
      omega
    refine ⟨u', by rw [curveChain_swap, hc, neg_zero], fun r hr => ?_, ?_, ?_⟩
    · rw [boundary_swap, hlow r hr, neg_zero]
    · rw [if_neg hpar, edgeSign_swap, hone]
    · rw [if_neg hpar, edgeSign_swap, hneg]

end DoorCharts

end FloerLinks.Detection
