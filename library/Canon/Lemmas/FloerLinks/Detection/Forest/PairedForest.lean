/-
Lemmas only: the forest of pushes of a refined paired chain.
-/
import Canon.Lemmas.FloerLinks.Detection.Forest.DoorSlits
import Canon.Lemmas.FloerLinks.Detection.Forest.PairedPushes

/-!
# The forest of a paired chain

The pushes of all squares of an odd refinement of a paired chain form a forest of pushes
(`FloerLinks.Detection.DoorCharts.pairedForest`), ordered by the rank of the squares and then
inside each.  Every vertex off the curve is among its new ones
(`FloerLinks.Detection.DoorCharts.pairedForest_all`), and a square pushed is sole free at each
(`FloerLinks.Detection.DoorCharts.pairedForest_soleFree`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

variable {ι : Type*} [Fintype ι] {lo hi : Vertex} {k : ℕ} {sq : ι → Square} {a : TongueState ι}
  {hS : IsCurve a.S a.next} {P : TonguePlan a.S a.next sq a.τ}

namespace DoorCharts

variable (C : DoorCharts k sq a hS P) (M : VertexPairing a.S sq a.τ)

open Classical in
/-- The cell, side of entry and rank of the push of a refined square. -/
noncomputable def pushSpec (x : ι × Fin k × Fin k) : (ℕ × ℕ) × CellSide × ℕ :=
  if h : ∃ s : (ℕ × ℕ) × CellSide × ℕ,
      C.IsPushData M x.1 s.1 s.2.1 s.2.2 ∧ (C.patch x.1).cell s.1 = x then h.choose
  else ((0, 0), .bottom, 0)

open Classical in
/-- The refined squares pushed. -/
noncomputable def pushedSquares : Finset (ι × Fin k × Fin k) :=
  Finset.univ.filter fun x => ∃ c d n, C.IsPushData M x.1 c d n ∧ (C.patch x.1).cell c = x

/-- The vertices of the push of a refined square. -/
noncomputable def pushEnd (i : Fin 4) (x : ι × Fin k × Fin k) : Vertex :=
  (C.patch x.1).pushVertex (C.pushSpec M x).1 (C.pushSpec M x).2.1 i

/-- The order of the pushes: by the rank of the square and within it. -/
noncomputable def pushRank (x : ι × Fin k × Fin k) : ℕ :=
  P.rank x.1 * (6 * k + 3) + (C.pushSpec M x).2.2

variable {C M}

/-- What is pushed. -/
theorem mem_pushedSquares {x : ι × Fin k × Fin k} :
    x ∈ C.pushedSquares M ↔ ∃ c d n, C.IsPushData M x.1 c d n ∧ (C.patch x.1).cell c = x := by
  simp [pushedSquares]

/-- A push is the one of its square. -/
theorem IsPushData.spec_eq {t : ι} {c : ℕ × ℕ} {d : CellSide} {n : ℕ} (hk : 13 ≤ k)
    (hodd : k % 2 = 1) (h : C.IsPushData M t c d n) :
    (C.patch t).cell c ∈ C.pushedSquares M ∧ C.pushSpec M ((C.patch t).cell c) = (c, d, n) ∧
      ∀ i, C.pushEnd M i ((C.patch t).cell c) = (C.patch t).pushVertex c d i := by
  set x := (C.patch t).cell c with hxdef
  have ht : x.1 = t := (C.chart t).fst_cell c
  have hex : ∃ s : (ℕ × ℕ) × CellSide × ℕ,
      C.IsPushData M x.1 s.1 s.2.1 s.2.2 ∧ (C.patch x.1).cell s.1 = x :=
    ⟨(c, d, n), ht.symm ▸ h, by rw [ht]⟩
  have hspec : C.pushSpec M x = (c, d, n) := by
    rw [pushSpec, dif_pos hex]
    have hs := hex.choose_spec
    generalize hex.choose = s at hs ⊢
    obtain ⟨hd, hcell⟩ := hs
    rw [ht] at hd hcell
    obtain ⟨hl₁, hl₂⟩ := hd.lt C M hk
    obtain ⟨h₁, h₂⟩ := h.lt C M hk
    have hc := (C.patch t).cell_inj _ _ hl₁ hl₂ h₁ h₂ (hcell.trans hxdef)
    rw [hc] at hd
    obtain ⟨hd', hn'⟩ := hd.unique C M hk hodd h
    exact Prod.ext hc (Prod.ext hd' hn')
  refine ⟨mem_pushedSquares.2 ⟨c, d, n, ht.symm ▸ h, by rw [ht]⟩, hspec, fun i => ?_⟩
  rw [pushEnd, hspec, ht]

/-- The data of a pushed square. -/
theorem exists_data (hk : 13 ≤ k) (hodd : k % 2 = 1) {x : ι × Fin k × Fin k}
    (hx : x ∈ C.pushedSquares M) :
    ∃ t c d n, C.IsPushData M t c d n ∧ x = (C.patch t).cell c ∧ t = x.1 ∧
      C.pushRank M x = P.rank t * (6 * k + 3) + n ∧ n < 6 * k + 3 ∧
      ∀ i, C.pushEnd M i x = (C.patch t).pushVertex c d i := by
  obtain ⟨c, d, n, hd, hcell⟩ := mem_pushedSquares.1 hx
  obtain ⟨-, hspec, hend⟩ := hd.spec_eq hk hodd
  rw [hcell] at hspec hend
  refine ⟨x.1, c, d, n, hd, hcell.symm, rfl, by rw [pushRank, hspec], ?_, hend⟩
  rcases hd with hd | ⟨e, y, -, -, -, rfl⟩
  · have := ring_rank_le (by have := M.doorOffset_bounds P hk x.1; omega) hd
    omega
  · split_ifs <;> omega

/-- The door of the first push of a root is on the refined curve. -/
theorem door_root (hk : 13 ≤ k) (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) {t : ι}
    (ht : P.rank t = 0) {m : ℕ} (hm : m < k) :
    edgePoint k (P.doorStart t) (P.doorStop t) m ∈ refinedCurve k a.S a.next ∧
      refinedNext k hS (edgePoint k (P.doorStart t) (P.doorStop t) m) =
        edgePoint k (P.doorStart t) (P.doorStop t) (m + 1) := by
  have hc := (P.curveChain_door_iff t).2 ht
  obtain ⟨t₀, t₁, -, -, e₀, e₁, hall⟩ := h.knot _ _ hc
  have hone : curveChain a.S a.next (P.doorStart t) (P.doorStop t) = 1 := by
    rcases hall t (by rw [P.edgeSign_door]; decide) with rfl | rfl
    exacts [e₀.symm.trans (P.edgeSign_door _), e₁.symm.trans (P.edgeSign_door _)]
  have hfwd : P.doorStart t ∈ a.S ∧ a.next (P.doorStart t) = P.doorStop t := by
    by_contra hn
    rw [curveChain, if_neg hn] at hone
    split_ifs at hone <;> omega
  rw [← hfwd.2]
  exact ⟨edgePoint_mem hS hfwd.1 (by omega) hm.le, refinedNext_edgePoint hS hfwd.1 hm⟩

/-- An inner end of a door that is new for a push is new for one of the same square. -/
theorem eq_of_newSide_inner (hk : 13 ≤ k) {t r : ι} {c c' : ℕ × ℕ} {d d' : CellSide} {n : ℕ}
    (hd : C.IsPushData M r c' d' n)
    (hin : IsInnerPoint k (cellRound c d 0) ∨ IsInnerPoint k (cellRound c d 1))
    (hside : IsNewSide ((C.patch r).pushVertex c' d' 0) ((C.patch r).pushVertex c' d' 1)
      ((C.patch r).pushVertex c' d' 2) ((C.patch r).pushVertex c' d' 3)
      ((C.patch t).pushVertex c d 0) ((C.patch t).pushVertex c d 1)) : r = t := by
  have hplace : (C.patch t).pushVertex c d 0 = (C.patch t).point (cellRound c d 0) ∧
      (C.patch t).pushVertex c d 1 = (C.patch t).point (cellRound c d 1) := by
    simp [FlatPatch.pushVertex, FlatPatch.place, C.orient t]
  rw [hplace.1, hplace.2] at hside
  have key : ∀ {p : ℕ × ℕ} {i : Fin 4}, IsInnerPoint k p →
      (C.patch t).point p = (C.patch r).pushVertex c' d' i → r = t := fun hp e =>
    (IsPushData.eq_of_inner hk hd hp e.symm).symm
  rcases hside with ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ | ⟨e₀, e₁⟩ <;> rcases hin with hp | hp <;>
    first | exact key hp e₀ | exact key hp e₁

variable (C M) in
/-- **The forest of pushes of a refined paired chain.** -/
noncomputable def pairedForest (hk : 13 ≤ k) (hodd : k % 2 = 1)
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) :
    PushForest (refinedSquare k sq) (refinedState k a hS) where
  pushed := C.pushedSquares M
  rank := C.pushRank M
  start := C.pushEnd M 0
  stop := C.pushEnd M 1
  fst := C.pushEnd M 2
  snd := C.pushEnd M 3
  circle x hx := by
    obtain ⟨t, c, d, n, hd, rfl, -, -, -, hend⟩ := exists_data hk hodd hx
    simpa only [hend] using (hd.canPush hk hodd h).circle
  notMem x hx := by
    obtain ⟨t, c, d, n, hd, rfl, -, -, -, hend⟩ := exists_data hk hodd hx
    simpa only [hend] using (hd.canPush hk hodd h).notMem
  ne x hx := by
    obtain ⟨t, c, d, n, hd, rfl, -, -, -, hend⟩ := exists_data hk hodd hx
    simpa only [hend] using (hd.canPush hk hodd h).ne
  disjoint x hx y hy w hw hw' := by
    obtain ⟨t, c, d, n, hd, rfl, -, -, -, hend⟩ := exists_data hk hodd hx
    obtain ⟨t', c', d', n', hd', rfl, -, -, -, hend'⟩ := exists_data hk hodd hy
    rw [hend, hend] at hw
    rw [hend', hend'] at hw'
    obtain ⟨rfl, rfl⟩ := hd.eq_of_new_eq hk hodd h hd' hw hw'
    rfl
  door x hx := by
    obtain ⟨t, c, d, n, hd, rfl, -, hrank, hn, hend⟩ := exists_data hk hodd hx
    rw [hend, hend]
    rcases hd.door_cases C M hk hodd with ⟨rfl, rfl⟩ | ⟨-, c', d', n', hd', hlt, hside⟩
    · obtain ⟨e₀, e₁⟩ := pushVertex_first (C := C) (M := M) hk t
      rw [e₀, e₁]
      obtain ⟨-, hj⟩ := M.doorOffset_bounds P hk t
      by_cases ht : P.rank t = 0
      · exact .inl (door_root hk h ht (by omega))
      obtain ⟨r, c', d', n', hd', hlt, -, hX, hY⟩ := exists_parentPush (C := C) (M := M) hk hodd ht
      have hside : IsNewSide ((C.patch r).pushVertex c' d' 0) ((C.patch r).pushVertex c' d' 1)
          ((C.patch r).pushVertex c' d' 2) ((C.patch r).pushVertex c' d' 3)
          (edgePoint k (P.doorStart t) (P.doorStop t) (M.doorOffset P k t))
          (edgePoint k (P.doorStart t) (P.doorStop t) (M.doorOffset P k t + 1)) :=
        .inr (.inl ⟨hX, hY⟩)
      obtain ⟨hmem, hspec, hend'⟩ := hd'.spec_eq hk hodd
      refine .inr ⟨_, hmem, ?_, by simpa only [hend'] using hside⟩
      have hn' : (C.pushSpec M ((C.patch r).cell c')).2.2 < 6 * k + 3 := by
        obtain ⟨_, _, _, n₁, -, -, e₁, hr₁, hn₁, -⟩ := exists_data hk hodd hmem
        rw [e₁, pushRank] at hr₁
        omega
      rw [hrank, pushRank, (C.chart r).fst_cell]
      calc P.rank r * (6 * k + 3) + (C.pushSpec M ((C.patch r).cell c')).2.2
          < P.rank r * (6 * k + 3) + (6 * k + 3) := by omega
        _ ≤ P.rank t * (6 * k + 3) := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right _ hlt
        _ ≤ P.rank t * (6 * k + 3) + n := Nat.le_add_right _ _
    · obtain ⟨hmem, hspec, hend'⟩ := hd'.spec_eq hk hodd
      refine .inr ⟨_, hmem, ?_, by simpa only [hend'] using hside⟩
      rw [hrank, pushRank, (C.chart t).fst_cell, hspec]
      exact Nat.add_lt_add_left hlt _
  door_inj x hx y hy hs hs' := by
    obtain ⟨t, c, d, n, hd, rfl, -, -, -, hend⟩ := exists_data hk hodd hx
    obtain ⟨t', c', d', n', hd', rfl, -, -, -, hend'⟩ := exists_data hk hodd hy
    rw [hend, hend'] at hs hs'
    obtain ⟨rfl, rfl⟩ := hd.eq_of_door_eq hk hodd h hd' hs hs'
    rfl
  against x hx := by
    obtain ⟨t, c, d, n, hd, rfl, -, -, -, hend⟩ := exists_data hk hodd hx
    simpa only [hend] using (hd.canPush hk hodd h).against
  free x hx := by
    obtain ⟨t, c, d, n, hd, rfl, -, -, -, hend⟩ := exists_data hk hodd hx
    simpa only [hend] using (hd.canPush hk hodd h).free
  fresh x hx := by
    obtain ⟨t, c, d, n, hd, rfl, -, -, -, hend⟩ := exists_data hk hodd hx
    simpa only [hend] using (hd.canPush hk hodd h).fresh
  slit_root x hx hl hst hst' := by
    obtain ⟨t, c, d, n, hd, rfl, -, -, -, hend⟩ := exists_data hk hodd hx
    simp only [hend] at hst hst' ⊢
    have hmem : (C.patch t).pushVertex c d 1 ∈ refinedCurve k a.S a.next :=
      hst' ▸ ((isCurve_refined hS).mem _).1 hst
    rcases hd.door_cases C M hk hodd with ⟨rfl, rfl⟩ | ⟨hin, -⟩
    · obtain ⟨e₀, e₁⟩ := pushVertex_first (C := C) (M := M) hk t
      rw [e₀] at hst ⊢
      rw [e₁] at ⊢
      obtain ⟨hj₀, hj⟩ := M.doorOffset_bounds P hk t
      have hne : edgeSign sq a.τ t (P.doorStart t) (P.doorStop t) ≠ 0 := by
        rw [P.edgeSign_door]
        decide
      have hadj := adjacent_of_boundary_ne_zero (right_ne_zero_of_mul hne)
      refine P.existsUnique_slit_piece h ?_ ⟨hadj, _, by omega, rfl, rfl⟩
      by_contra ht
      exact edgePoint_notMem_refinedCurve hS hadj
        (by_contra fun hc => ht ((P.curveChain_door_iff t).1 hc)) (by omega) (by omega) hst
    · exfalso
      simp only [FlatPatch.pushVertex, FlatPatch.place, C.orient t, if_true,
        Matrix.cons_val_zero, Matrix.cons_val_one] at hst hmem
      rcases hin with hin | hin
      exacts [(C.patch t).notMem _ hin hst, (C.patch t).notMem _ hin hmem]
  slit_child x hx y hy hl hside := by
    obtain ⟨t, c, d, n, hd, rfl, -, -, -, hend⟩ := exists_data hk hodd hx
    obtain ⟨r, c', d', n', hd', rfl, -, -, -, hend'⟩ := exists_data hk hodd hy
    simp only [hend, hend'] at hside ⊢
    change a.lev ((C.patch t).cell c).1 = 0 at hl
    change a.lev ((C.patch r).cell c').1 = 0 ∧ _
    rw [(C.chart t).fst_cell] at hl
    rw [(C.chart r).fst_cell]
    rcases hd.door_cases C M hk hodd with ⟨rfl, rfl⟩ | ⟨hin, -⟩
    · obtain ⟨e₀, e₁⟩ := pushVertex_first (C := C) (M := M) hk t
      rw [e₀, e₁] at hside ⊢
      set X := edgePoint k (P.doorStart t) (P.doorStop t) (M.doorOffset P k t)
      set Y := edgePoint k (P.doorStart t) (P.doorStop t) (M.doorOffset P k t + 1)
      obtain ⟨hj₀, hj⟩ := M.doorOffset_bounds P hk t
      -- one end of the side is new for the push
      obtain ⟨w, hw, hwXY⟩ : ∃ w, (w = (C.patch r).pushVertex c' d' 2 ∨
          w = (C.patch r).pushVertex c' d' 3) ∧ (w = X ∨ w = Y) := by
        rcases hside with ⟨-, h₁⟩ | ⟨h₀, -⟩ | ⟨h₀, -⟩
        exacts [⟨_, .inl rfl, .inr h₁.symm⟩, ⟨_, .inl rfl, .inl h₀.symm⟩,
          ⟨_, .inr rfl, .inl h₀.symm⟩]
      have hnot := (hd'.canPush hk hodd h).notMem
      have ht : P.rank t ≠ 0 := fun ht => by
        obtain ⟨h₀, h₁⟩ := door_root (hS := hS) (m := M.doorOffset P k t) hk h ht (by omega)
        have hY : Y ∈ refinedCurve k a.S a.next :=
          (door_root (hS := hS) (m := M.doorOffset P k t + 1) hk h ht (by omega)).1
        rcases hwXY with rfl | rfl <;> rcases hw with e | e
        exacts [hnot.1 (e ▸ h₀), hnot.2 (e ▸ h₀), hnot.1 (e ▸ hY), hnot.2 (e ▸ hY)]
      obtain ⟨q, c₁, d₁, n₁, hd₁, -, ho, hX, hY⟩ :=
        exists_parentPush (C := C) (M := M) hk hodd ht
      obtain ⟨hrq, -⟩ : r = q ∧ c' = c₁ :=
        hd'.eq_of_new_eq hk hodd h hd₁ hw
          (hwXY.elim (fun e => .inl (e.trans hX)) fun e => .inr (e.trans hY))
      subst hrq
      have hneg : edgeSign sq a.τ r (P.doorStart t) (P.doorStop t) = -1 := by
        obtain ⟨p, hp, -, hps⟩ := P.exists_parent_door ht
        obtain ⟨o, -, huniq⟩ := P.existsUnique_owns t _ _ (P.alone _ _ _ ho).1
          (by rw [P.edgeSign_door]; decide)
        rwa [(huniq r ho).trans (huniq p hp).symm]
      exact P.slit_piece_of_parent h hl ho hneg
        ⟨adjacent_of_boundary_ne_zero (right_ne_zero_of_mul
          (hneg.trans_ne (by decide) : edgeSign sq a.τ r (P.doorStart t) (P.doorStop t) ≠ 0)),
          _, by omega, rfl, rfl⟩
    · obtain rfl := eq_of_newSide_inner hk hd' hin hside
      refine ⟨hl, fun s hs => ?_⟩
      have hlev : (C.patch r).level = 0 := (C.chart r).level_eq.trans hl
      simp only [FlatPatch.pushVertex, FlatPatch.place, C.orient r, if_true,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rcases hin with hin | hin
      exacts [(C.patch r).slit_of_inner hin hlev (.inl rfl) s hs,
        (C.patch r).slit_of_inner hin hlev (.inr rfl) s hs]

/-- Every vertex off the refined curve is new in the forest. -/
theorem pairedForest_all (hk : 13 ≤ k) (hodd : k % 2 = 1)
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) (x : ι × Fin k × Fin k) (v : Vertex)
    (hv : v ∈ squareVertices (refinedSquare k sq x)) (hvS : v ∉ (refinedState k a hS).S) :
    ∃ r ∈ (C.pairedForest M hk hodd h).pushed,
      v = (C.pairedForest M hk hodd h).fst r ∨ v = (C.pairedForest M hk hodd h).snd r := by
  obtain ⟨t, c, d, n, hd, hnew⟩ := exists_pushData_of_mem C M hk hodd h hv hvS
  obtain ⟨hmem, -, hend⟩ := hd.spec_eq hk hodd
  exact ⟨_, hmem, hnew.imp (fun e => e.trans (hend 2).symm) fun e => e.trans (hend 3).symm⟩

/-- A pushed square is sole free at its new vertices. -/
theorem pairedForest_soleFree (hk : 13 ≤ k) (hodd : k % 2 = 1)
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) {x : ι × Fin k × Fin k}
    (hx : x ∈ (C.pairedForest M hk hodd h).pushed) {w : Vertex}
    (hw : w = (C.pairedForest M hk hodd h).fst x ∨ w = (C.pairedForest M hk hodd h).snd x) :
    IsSoleFreeAt (refinedSquare k sq) (refinedState k a hS).τ x w := by
  obtain ⟨t, c, d, n, hd, rfl, -, -, -, hend⟩ := exists_data hk hodd hx
  exact hd.isSoleFreeAt hk hodd h (hw.imp (fun e => e.trans (hend 2)) fun e => e.trans (hend 3))

end DoorCharts

end FloerLinks.Detection
