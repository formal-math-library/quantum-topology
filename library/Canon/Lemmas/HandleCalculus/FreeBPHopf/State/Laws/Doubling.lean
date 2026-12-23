/-
The laws of doubled chords on layered states.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.PairLaws
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Kind

/-!
# Doubling a chord

Doubling passes crossings, turns a minimum into two, is coassociative, and the two copies may be
joined, closed or exchanged.

* `HandleCalculus.FreeBP.OpsData.dbl_cross_left`, `dbl_cross_left'`, `dbl_cross_right`: doubling
  passes a crossing with another chord.
* `HandleCalculus.FreeBP.OpsData.dbl_cup`, `dbl_assoc`, `dbl_twist`, `dbl_cap_left`,
  `dbl_cap_right`, `dbl_close`: the laws at the ends of one chord.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

/-- The position from which a position of a layout with a doubled chord comes. -/
def undblShift (p q y : ℕ) : ℕ :=
  if y ≤ p then y else if y = p + 1 then p else if y ≤ q then y - 1
  else if y ≤ q + 2 then q else y - 2

/-- Away from the doubled chord the positions come back. -/
theorem undblShift_dblShift {p q y : ℕ} (_hpq : p < q) (_h₁ : y ≠ p) (_h₂ : y ≠ q) :
    undblShift p q (dblShift p q y) = y := by
  simp only [undblShift, dblShift]
  split_ifs <;> omega

/-- The exchange of two neighbours, by cases. -/
theorem swap_succ_cases (i y : ℕ) :
    y = i ∧ Equiv.swap i (i + 1) y = i + 1 ∨ y = i + 1 ∧ Equiv.swap i (i + 1) y = i ∨
      y ≠ i ∧ y ≠ i + 1 ∧ Equiv.swap i (i + 1) y = y := by
  rw [swap_succ_apply]
  split_ifs <;> omega

/-- The new name of a position after a doubling, by cases. -/
theorem dblShift_cases (p q y : ℕ) :
    y < p ∧ dblShift p q y = y ∨ p ≤ y ∧ y < q ∧ dblShift p q y = y + 1 ∨
      p ≤ y ∧ q ≤ y ∧ dblShift p q y = y + 2 := by
  simp only [dblShift]
  split_ifs <;> omega

/-- The layout with a doubled chord. -/
def dblList (p q : ℕ) (pre post : List Chord) : List Chord :=
  pre.map (reChord (dblShift p q)) ++
    (p, q + 2) :: (p + 1, q + 1) :: post.map (reChord (dblShift p q))

/-- A chord of a layout with a doubled chord ends where a chord of the layout ends. -/
theorem has_undbl {p q : ℕ} {pre post : List Chord} (hl : Good (pre ++ (p, q) :: post))
    {w : Chord} (hw : w ∈ pre ++ post) {y : ℕ} (h : Has (reChord (dblShift p q) w) y) :
    Has w (undblShift p q y) := by
  have hg := OpsData.good_cons_middle hl
  have hpq : p < q := hg.lt (p, q) (by simp)
  obtain ⟨h₁, h₂, -⟩ := hg.avoid hw
  rcases h with rfl | rfl
  · exact Or.inl (undblShift_dblShift hpq h₁.1 h₂.1).symm
  · exact Or.inr (undblShift_dblShift hpq h₁.2 h₂.2).symm

/-- A copy of the doubled chord ends where that chord ends. -/
theorem has_undbl_copy {p q y : ℕ} (hpq : p < q) {w : Chord}
    (hw : w = (p, q + 2) ∨ w = (p + 1, q + 1)) (h : Has w y) :
    Has ((p, q) : Chord) (undblShift p q y) := by
  rcases hw with rfl | rfl <;> rcases h with rfl | rfl <;>
    simp only [Has, undblShift] <;> split_ifs <;> omega

/-- Two positions met by one chord after a doubling come from positions met by one chord. -/
theorem exists_has_undbl {p q : ℕ} {pre post : List Chord} (hl : Good (pre ++ (p, q) :: post))
    {w : Chord} (hw : w ∈ dblList p q pre post) {y z : ℕ} (hy : Has w y) (hz : Has w z) :
    ∃ v ∈ pre ++ (p, q) :: post, Has v (undblShift p q y) ∧ Has v (undblShift p q z) := by
  simp only [dblList, List.mem_append, List.mem_cons, List.mem_map] at hw
  rcases hw with ⟨v, hv, rfl⟩ | rfl | rfl | ⟨v, hv, rfl⟩
  · exact ⟨v, by simp [hv], has_undbl hl (by simp [hv]) hy, has_undbl hl (by simp [hv]) hz⟩
  · exact ⟨(p, q), by simp, has_undbl_copy (hl.lt (p, q) (by simp)) (Or.inl rfl) hy,
      has_undbl_copy (hl.lt (p, q) (by simp)) (Or.inl rfl) hz⟩
  · exact ⟨(p, q), by simp, has_undbl_copy (hl.lt (p, q) (by simp)) (Or.inr rfl) hy,
      has_undbl_copy (hl.lt (p, q) (by simp)) (Or.inr rfl) hz⟩
  · exact ⟨v, by simp [hv], has_undbl hl (by simp [hv]) hy, has_undbl hl (by simp [hv]) hz⟩

/-- Doubling keeps the comparison of heights at two positions. -/
theorem above_dbl {p q P Q P' Q' : ℕ} {pre post : List Chord}
    (hl : Good (pre ++ (p, q) :: post)) (h : Above P Q (pre ++ (p, q) :: post))
    (hne : ¬ (Has ((p, q) : Chord) P ∧ Has ((p, q) : Chord) Q))
    (hP : undblShift p q P' = P) (hQ : undblShift p q Q' = Q) :
    Above P' Q' (dblList p q pre post) := by
  have hpq : p < q := hl.lt (p, q) (by simp)
  have hold : ∀ {w : Chord} {y : ℕ}, w ∈ pre ++ post → Has (reChord (dblShift p q) w) y →
      Has w (undblShift p q y) := fun hw h => has_undbl hl hw h
  have hcopy : ∀ {w : Chord} {y : ℕ}, (w = (p, q + 2) ∨ w = (p + 1, q + 1)) → Has w y →
      Has ((p, q) : Chord) (undblShift p q y) := fun hw h => has_undbl_copy hpq hw h
  subst hP hQ
  simp only [Above, List.pairwise_append, List.pairwise_cons, List.mem_cons] at h
  obtain ⟨h₁, ⟨h₂, h₃⟩, h₄⟩ := h
  simp only [Above, dblList, List.pairwise_append, List.pairwise_cons, List.pairwise_map,
    List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  refine ⟨h₁.imp_of_mem fun hu hv r e => r ⟨hold (by simp [hu]) e.1, hold (by simp [hv]) e.2⟩,
    ⟨⟨fun e => hne ⟨hcopy (Or.inr rfl) e.2, hcopy (Or.inl rfl) e.1⟩,
      fun v hv e => h₂ v hv ⟨hcopy (Or.inl rfl) e.1, hold (by simp [hv]) e.2⟩⟩,
      fun v hv e => h₂ v hv ⟨hcopy (Or.inr rfl) e.1, hold (by simp [hv]) e.2⟩,
      h₃.imp_of_mem fun hu hv r e => r ⟨hold (by simp [hu]) e.1, hold (by simp [hv]) e.2⟩⟩,
    fun u hu => ⟨fun e => h₄ u hu _ (Or.inl rfl) ⟨hold (by simp [hu]) e.1,
        hcopy (Or.inl rfl) e.2⟩,
      fun e => h₄ u hu _ (Or.inl rfl) ⟨hold (by simp [hu]) e.1, hcopy (Or.inr rfl) e.2⟩,
      fun v hv e => h₄ u hu v (Or.inr hv) ⟨hold (by simp [hu]) e.1, hold (by simp [hv]) e.2⟩⟩⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- The state of a crossing in range. -/
theorem act_cross_val {o : Bool} {i : ℕ} {t : d.St A} {l : List Chord} {x : Elem A X}
    (e : t.1 = (d.swapData A).cls (l, x)) (hi : i + 1 < 2 * l.length) :
    (d.act (.cross o) i t).1 = (d.swapData A).cross o i ((d.swapData A).cls (l, x)) := by
  rw [d.act_val (show i + (Gen.cross o).arity ≤ _ by
    rw [e, SwapData.ends_cls]; simp only [Gen.arity]; omega), e]
  rfl

/-- The state of a doubling, read with the chord in any place. -/
theorem dblAct_cls {p q : ℕ} {t : d.St A} {pre post : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (pre ++ (p, q) :: post, x))
    (hq : q < 2 * (pre ++ (p, q) :: post).length)
    (e : t.1 = (d.swapData A).cls (pre ++ (p, q) :: post, x)) :
    (d.dblAct p t).1 = (d.swapData A).cls
      (dblList p q pre post, place pre.length (splitMap d.comul) x) := by
  have hm : (d.layeredOps A).mate t p = q := by
    show (d.swapData A).mate t.1 p = q
    rw [e, SwapData.mate_cls]
    exact (mateIn_left hx.good (u := (p, q)) (by simp)).1
  have h : (d.layeredOps A).IsLeftEnd t p := by
    refine ⟨?_, ?_⟩ <;> rw [hm]
    · exact hx.good.lt (p, q) (by simp)
    · show q < (d.swapData A).ends t.1
      rw [e, SwapData.ends_cls]
      exact hq
  rw [d.dblAct_val h, e]
  exact d.double_cls hx

/-- Doubling passes a crossing of its chord with another one. -/
theorem dbl_cross_of (o : Bool) {i j₁ j₂ p q p' q' : ℕ} (s : d.St A)
    (hs : (d.layeredOps A).IsLeftEnd s p) (hq : (d.layeredOps A).mate s p = q)
    (hi : i + 1 < (d.layeredOps A).size s) (hne : (d.layeredOps A).mate s i ≠ i + 1)
    (h' : relabel i (p, q) = (p', q'))
    (h₁ : relabel j₂ (relabel j₁ (p, q + 2)) = (p', q' + 2))
    (h₂ : relabel j₂ (relabel j₁ (p + 1, q + 1)) = (p' + 1, q' + 1))
    (hσ : ∀ y, y ≠ p → y ≠ q → dblShift p' q' (Equiv.swap i (i + 1) y) =
      Equiv.swap j₂ (j₂ + 1) (Equiv.swap j₁ (j₁ + 1) (dblShift p q y)))
    (hj₁ : undblShift p q j₁ = i ∧ undblShift p q (j₁ + 1) = i + 1 ∧
      j₁ + 1 < (d.layeredOps A).size s + 2)
    (hj₂ : undblShift p q (Equiv.swap j₁ (j₁ + 1) j₂) = i ∧
      undblShift p q (Equiv.swap j₁ (j₁ + 1) (j₂ + 1)) = i + 1 ∧
      j₂ + 1 < (d.layeredOps A).size s + 2) :
    (d.layeredOps A).dbl p' ((d.layeredOps A).cross o i s) =
      (d.layeredOps A).cross o j₂ ((d.layeredOps A).cross o j₁ ((d.layeredOps A).dbl p s)) := by
  have hup : ∀ j, upper o j = j ∨ upper o j = j + 1 := fun j => by cases o <;> simp [upper]
  obtain ⟨a, b, rest, x, hv, hr, e, ha, hb⟩ := s.2.front₂
    (p := upper o i) (r := lower o i)
    (show upper o i < (d.swapData A).ends s.1 by
      rcases hup i with h | h <;> rw [h] <;> [exact Nat.lt_of_succ_lt hi; exact hi])
    (show lower o i < (d.swapData A).ends s.1 by
      cases o <;> simp only [lower, if_true, Bool.false_eq_true, if_false] <;>
        [exact Nat.lt_of_succ_lt hi; exact hi])
    (by cases o <;> simp [upper, lower])
    (by
      cases o <;> simp only [upper, lower, if_true, Bool.false_eq_true, if_false]
      · intro hc
        have := (d.mate_spec s hi).2.1
        simp only [layeredOps] at this
        rw [hc] at this
        exact hne this
      · exact hne)
  change (d.swapData A).mate s.1 p = q at hq
  change (d.swapData A).mate s.1 i ≠ i + 1 at hne
  change i + 1 < (d.swapData A).ends s.1 at hi
  have hs₂ : q < (d.swapData A).ends s.1 := hq ▸ hs.2
  have hpq : p < q := hq ▸ hs.1
  rw [← e] at hq hne hi hs₂
  have hu : (p, q) ∈ a :: b :: rest := by
    rw [SwapData.ends_cls] at hs₂
    obtain ⟨u, hu, hup'⟩ := hr.exists_has hv.good (show p < _ by omega)
    rw [SwapData.mate_cls, mateIn_of_mem hv.good hu hup'] at hq
    have := hv.good.lt u hu
    obtain rfl : u = (p, q) := by
      unfold farEnd Has at *
      refine Prod.ext ?_ ?_ <;> split_ifs at hq <;> simp only <;> omega
    exact hu
  have hab : Above (upper o i) (lower o i) (a :: b :: rest) := SwapData.above_of_cons hv.good ha
  have hn : (i, i + 1) ∉ a :: b :: rest := fun h => by
    rw [SwapData.mate_cls] at hne
    exact hne (mateIn_left hv.good h).1
  generalize a :: b :: rest = l at hv hr e hu hab hn hi hs₂
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hu
  rw [SwapData.ends_cls] at hi hs₂
  have hne' : ¬ (Has ((p, q) : Chord) i ∧ Has ((p, q) : Chord) (i + 1)) := fun h => hn (by
    have : ((i, i + 1) : Chord) = (p, q) := by
      unfold Has at h
      refine Prod.ext ?_ ?_ <;> simp only at * <;> omega
    rw [this]
    exact hu)
  -- the crossing first
  obtain ⟨e₁, v₁⟩ := (d.swapData A).cross_cls_map (o := o) hv hn hab
  simp only [List.map_append, List.map_cons, h'] at e₁ v₁
  have L₁ := (d.act_cross_val (o := o) e.symm hi).trans e₁
  have L₂ := d.dblAct_cls v₁ (by
    have := congrArg Prod.snd h'
    simp only [relabel, swap_succ_apply] at this
    simp only [List.length_append, List.length_cons, List.length_map] at hi hs₂ ⊢
    split_ifs at this <;> omega) L₁
  -- the doubling first
  have R₀ := d.dblAct_cls hv hs₂ e.symm
  have vD : (d.swapData A).Valid (dblList p q pre post, place pre.length (splitMap d.comul) x) := by
    simpa [dblList, BlockKind.block, BlockKind.shift, BlockKind.out, kindMap] using
      (d.computes (K := .dbl p q) trivial (pre := pre) (post := post) (x := x)
        (by simpa [BlockKind.block] using hv)).2
  have hmem : ∀ {j j' : ℕ}, undblShift p q j = i → undblShift p q j' = i + 1 →
      ∀ w ∈ dblList p q pre post, Has w j → Has w j' → False := fun hj hj' w hw h h' => by
    obtain ⟨v, hv', g, g'⟩ := exists_has_undbl hv.good hw h h'
    rw [hj] at g
    rw [hj'] at g'
    have := hv.good.lt v hv'
    apply hn
    obtain rfl : v = (i, i + 1) := by
      unfold Has at g g'
      refine Prod.ext ?_ ?_ <;> simp only <;> omega
    exact hv'
  have hlen : (d.layeredOps A).size s + 2 = 2 * (dblList p q pre post).length := by
    show (d.swapData A).ends s.1 + 2 = _
    rw [← e, SwapData.ends_cls]
    simp [dblList]
    omega
  obtain ⟨e₂, v₂⟩ := (d.swapData A).cross_cls_map (o := o) (i := j₁) vD
    (fun h => hmem hj₁.1 hj₁.2.1 _ h (Or.inl rfl) (Or.inr rfl))
    (above_dbl hv.good hab (by
        cases o <;> simp only [upper, lower, if_true, Bool.false_eq_true, if_false]
        · exact fun h => hne' ⟨h.2, h.1⟩
        · exact hne')
      (by cases o <;> simp [upper, hj₁.1, hj₁.2.1]) (by cases o <;> simp [lower, hj₁.1, hj₁.2.1]))
  have R₁ := (d.act_cross_val (o := o) (i := j₁) R₀ (by omega)).trans e₂
  obtain ⟨e₃, -⟩ := (d.swapData A).cross_cls_map (o := o) (i := j₂) v₂
    (fun h => by
      rw [mem_map_relabel] at h
      exact hmem hj₂.1 hj₂.2.1 _ h (Or.inl rfl) (Or.inr rfl))
    (above_map.2 (above_dbl hv.good hab (by
        cases o <;> simp only [upper, lower, if_true, Bool.false_eq_true, if_false]
        · exact fun h => hne' ⟨h.2, h.1⟩
        · exact hne')
      (by cases o <;> simp [upper, hj₂.1, hj₂.2.1]) (by cases o <;> simp [lower, hj₂.1, hj₂.2.1])))
  have R₂ := (d.act_cross_val (o := o) (i := j₂) R₁
    (by rw [List.length_map]; omega)).trans e₃
  refine Subtype.ext (L₂.trans (Eq.trans ?_ R₂.symm))
  rw [List.length_map]
  refine congrArg (fun m => (d.swapData A).cls (m, _)) ?_
  have hmap : ∀ w ∈ pre ++ post, reChord (dblShift p' q') (relabel i w) =
      relabel j₂ (relabel j₁ (reChord (dblShift p q) w)) := fun w hw => by
    obtain ⟨g₁, g₂, -⟩ := (good_cons_middle hv.good).avoid hw
    exact Prod.ext (hσ _ g₁.1 g₂.1) (hσ _ g₁.2 g₂.2)
  simp only [dblList, List.map_append, List.map_cons, List.map_map, h₁, h₂]
  congr 1
  · exact List.map_congr_left fun w hw => hmap w (List.mem_append_left _ hw)
  · congr 2
    exact List.map_congr_left fun w hw => hmap w (List.mem_append_right _ hw)

/-- The chord with given left end and given mate ends among the ends. -/
theorem isLeftEnd_of_mate {p q : ℕ} {s : d.St A} (hq : (d.layeredOps A).mate s p = q) (h : p < q)
    (hs : q < (d.layeredOps A).size s) : (d.layeredOps A).IsLeftEnd s p :=
  ⟨hq ▸ h, hq ▸ hs⟩

/-- Doubling passes a crossing at the left end, the other chord to the right of it. -/
theorem dbl_cross_left (o : Bool) (p : ℕ) (s : d.St A) (hs : (d.layeredOps A).IsLeftEnd s p)
    (hlt : p + 1 < (d.layeredOps A).mate s p) :
    (d.layeredOps A).dbl (p + 1) ((d.layeredOps A).cross o p s) =
      (d.layeredOps A).cross o p ((d.layeredOps A).cross o (p + 1)
        ((d.layeredOps A).dbl p s)) := by
  have h2 := hs.2
  generalize hq : (d.layeredOps A).mate s p = q at hlt h2
  refine d.dbl_cross_of o (q := q) (q' := q) s hs hq (by omega) (by omega) ?_ ?_ ?_
    (fun y _ _ => ?_) ⟨?_, ?_, by omega⟩ ⟨?_, ?_, by omega⟩
  case refine_4 =>
    have := swap_succ_cases p y
    have := dblShift_cases (p + 1) q (Equiv.swap p (p + 1) y)
    have := dblShift_cases p q y
    have := swap_succ_cases (p + 1) (dblShift p q y)
    have := swap_succ_cases p (Equiv.swap (p + 1) ((p + 1) + 1) (dblShift p q y))
    omega
  all_goals
    simp only [relabel, swap_succ_apply, undblShift, Prod.mk.injEq]
    split_ifs <;> omega

/-- Doubling passes a crossing at the left end, the other chord to the left of it. -/
theorem dbl_cross_left' (o : Bool) (p : ℕ) (s : d.St A)
    (hs : (d.layeredOps A).IsLeftEnd s (p + 1)) (hne : (d.layeredOps A).mate s (p + 1) ≠ p) :
    (d.layeredOps A).dbl p ((d.layeredOps A).cross o p s) =
      (d.layeredOps A).cross o (p + 1) ((d.layeredOps A).cross o p
        ((d.layeredOps A).dbl (p + 1) s)) := by
  have h1 := hs.1
  have h2 := hs.2
  have hm : (d.layeredOps A).mate s p ≠ p + 1 := fun h => by
    have := (d.mate_spec s (show p < (d.layeredOps A).size s by omega)).2.1
    rw [h] at this
    exact hne this
  generalize hq : (d.layeredOps A).mate s (p + 1) = q at h1 h2
  refine d.dbl_cross_of o (q := q) (q' := q) s hs hq (by omega) hm ?_ ?_ ?_
    (fun y _ _ => ?_) ⟨?_, ?_, by omega⟩ ⟨?_, ?_, by omega⟩
  case refine_4 =>
    have := swap_succ_cases p y
    have := dblShift_cases p q (Equiv.swap p (p + 1) y)
    have := dblShift_cases (p + 1) q y
    have := swap_succ_cases p (dblShift (p + 1) q y)
    have := swap_succ_cases (p + 1) (Equiv.swap p (p + 1) (dblShift (p + 1) q y))
    omega
  all_goals
    simp only [relabel, swap_succ_apply, undblShift, Prod.mk.injEq]
    split_ifs <;> omega

/-- Doubling passes a crossing at the right end, the other chord to the right of it. -/
theorem dbl_cross_right (o : Bool) (p q : ℕ) (s : d.St A) (hq : (d.layeredOps A).mate s p = q)
    (hpq : p < q) (hi : q + 1 < (d.layeredOps A).size s) :
    (d.layeredOps A).dbl p ((d.layeredOps A).cross o q s) =
      (d.layeredOps A).cross o (q + 1) ((d.layeredOps A).cross o (q + 2)
        ((d.layeredOps A).dbl p s)) := by
  have hm : (d.layeredOps A).mate s q ≠ q + 1 := fun h => by
    have := (d.mate_spec s (show p < (d.layeredOps A).size s by omega)).2.1
    rw [hq, h] at this
    omega
  refine d.dbl_cross_of o (q := q) (q' := q + 1) s (d.isLeftEnd_of_mate hq hpq (by omega)) hq hi hm
    ?_ ?_ ?_ (fun y _ _ => ?_) ⟨?_, ?_, by omega⟩ ⟨?_, ?_, by omega⟩
  case refine_4 =>
    have := swap_succ_cases q y
    have := dblShift_cases p (q + 1) (Equiv.swap q (q + 1) y)
    have := dblShift_cases p q y
    have := swap_succ_cases (q + 2) (dblShift p q y)
    have := swap_succ_cases (q + 1) (Equiv.swap (q + 2) ((q + 2) + 1) (dblShift p q y))
    omega
  all_goals
    simp only [relabel, swap_succ_apply, undblShift, Prod.mk.injEq]
    split_ifs <;> omega

/-- A layout with a chord has a factor. -/
theorem one_le_len {u : Chord} {l : List Chord} {x : Elem A X}
    (hv : (d.swapData A).Valid (u :: l, x)) : 1 ≤ x.1 := by
  have : x.1 = (u :: l).length := hv.len
  simp only [List.length_cons] at this
  omega

/-- States of equal layouts with equal elements agree. -/
theorem cls_congr {l l' : List Chord} {x y : Elem A X} (h₁ : l = l') (h₂ : x = y) :
    (d.swapData A).cls (l, x) = (d.swapData A).cls (l', y) := by
  rw [h₁, h₂]

/-- A placed exchange on two factors that follows a placed doubling. -/
theorem place_split_two (g : X ⊗ X ⟶ X ⊗ X) {x : Elem A X} (hx : 1 ≤ x.1) :
    place 0 (twoMap g) (place 0 (splitMap d.comul) x) = place 0 (splitMap (d.comul ≫ g)) x := by
  rw [place_place _ _ (show 0 + 1 ≤ x.1 by omega)]
  congr 1
  simp [splitMap, twoMap]

/-- A crossing at a block of two chords on top. -/
theorem cross_top_pass {o : Bool} {j : ℕ} {t : d.St A} {a b : Chord} {rest : List Chord}
    {x : Elem A X} (hx : (d.swapData A).Valid (a :: b :: rest, x))
    (ha : Has a (upper o j)) (hb : Has b (lower o j))
    (e : t.1 = (d.swapData A).cls (a :: b :: rest, x))
    (hj : j + 1 < 2 * (rest.length + 2)) :
    (d.act (.cross o) j t).1 = (d.swapData A).cls (relabel j a :: relabel j b :: rest, x) ∧
      (d.swapData A).Valid (relabel j a :: relabel j b :: rest, x) := by
  obtain ⟨e', v⟩ := d.computes (K := .pass o j a b) ⟨ha, hb⟩ (pre := []) (post := rest)
    (x := x) (by simpa [BlockKind.block] using hx)
  simp only [BlockKind.block, BlockKind.shift, BlockKind.out, kindMap, map_shift_cross,
    List.nil_append, List.cons_append] at e' v
  exact ⟨(d.act_cross_val e (by simpa using hj)).trans e', v⟩

/-- The two top chords exchanged. -/
theorem top_exchange {a b : Chord} {rest : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (a :: b :: rest, x)) :
    (d.swapData A).Valid (b :: a :: rest, place 0 (twoMap (d.exch a b)) x) ∧
      (d.swapData A).cls (a :: b :: rest, x) =
        (d.swapData A).cls (b :: a :: rest, place 0 (twoMap (d.exch a b)) x) :=
  ⟨SwapData.Valid.exchange (S := d.swapData A) (pre := []) hx,
    (d.swapData A).cls_exchange (pre := []) hx⟩

/-- A doubled minimum is two minima. -/
theorem dbl_cup (h : OpsLaws d) (i : ℕ) (s : d.St A) (hi : i ≤ (d.layeredOps A).size s) :
    (d.layeredOps A).dbl i ((d.layeredOps A).cup i s) =
      (d.layeredOps A).cup (i + 1) ((d.layeredOps A).cup i s) := by
  obtain ⟨l, x, hv, hr, e⟩ := s.2
  change i ≤ (d.swapData A).ends s.1 at hi
  rw [← e, SwapData.ends_cls] at hi
  have hc := d.genOp_cup_top i hv
  have hc' : (d.act .cup i s).1 = _ :=
    (d.act_val (g := .cup) (s := s) (by
      rw [← e, SwapData.ends_cls]
      simpa [Gen.arity] using hi)).trans ((congrArg _ e.symm).trans hc)
  obtain ⟨-, v₁⟩ := d.computes (K := .cup i) trivial (pre := []) (post := l) (x := x)
    (by simpa [BlockKind.block] using hv)
  simp only [BlockKind.shift, BlockKind.out, kindMap, List.map_nil, List.nil_append,
    List.singleton_append, List.length_nil] at v₁
  have L := d.dblAct_cls (pre := []) v₁ (by simp; omega) hc'
  obtain ⟨e₂, -⟩ := d.computes (K := .cup (i + 1)) trivial (pre := [(i, i + 1)])
    (post := l.map (reChord (genShift .cup i))) (x := place 0 (insertMap d.unit) x)
    (by simpa [BlockKind.block] using v₁)
  have R : (d.act .cup (i + 1) (d.act .cup i s)).1 = _ :=
    (d.act_val (g := .cup) (i := i + 1) (s := d.act .cup i s) (by
      rw [hc', SwapData.ends_cls]
      simp [Gen.arity]
      omega)).trans ((congrArg _ (by simpa [BlockKind.block] using hc')).trans e₂)
  refine Subtype.ext (L.trans (Eq.trans ?_ R.symm))
  have hp : genShift .cup (i + 1) i = i ∧ genShift .cup (i + 1) (i + 1) = i + 3 := by
    simp [genShift, Gen.arity, Gen.coarity]
  simp only [dblList, BlockKind.shift, BlockKind.out, kindMap, List.map_nil, List.nil_append,
    List.map_cons, List.singleton_append, List.length_nil, List.length_cons,
    show reChord (genShift .cup (i + 1)) (i, i + 1) = (i, i + 3) from Prod.ext hp.1 hp.2]
  refine d.cls_congr ?_ ?_
  · simp only [List.map_map]
    congr 2
    refine List.map_congr_left fun w _ => ?_
    simp only [Function.comp_apply, reChord, dblShift, genShift, Gen.arity, Gen.coarity]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  · rw [place_place _ _ (Nat.zero_le _), show 0 + 1 = 1 + 0 from rfl,
      ← place_behind (insertMap d.unit) (x := place 0 (insertMap d.unit) x) (k := 0)
        (by have := place_fst (A := A) (k := 0) (insertMap d.unit) (x := x) (Nat.zero_le _); omega),
      place_place _ _ (Nat.zero_le _), behind_insertMap]
    refine congrArg (fun m => place (A := A) 0 m x) ?_
    show (d.unit ≫ (powOne X).inv) ≫ (powOne X).hom ≫ d.comul ≫ (powTwo X).inv =
      (d.unit ≫ (powOne X).inv) ≫ (powOne X).hom ≫ (ρ_ X).inv ≫ X ◁ d.unit ≫ (powTwo X).inv
    simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h.unit_comul]

/-- Doubling is coassociative. -/
theorem dbl_assoc (h : OpsLaws d) (p : ℕ) (s : d.St A) (hs : (d.layeredOps A).IsLeftEnd s p) :
    (d.layeredOps A).dbl p ((d.layeredOps A).dbl p s) =
      (d.layeredOps A).dbl (p + 1) ((d.layeredOps A).dbl p s) := by
  obtain ⟨q, l, x, hv, hr, hpq, e, -⟩ := d.left_repr s hs
  have hlen : 1 ≤ x.1 := d.one_le_len hv
  have hsize : q < 2 * (l.length + 1) := by simpa using hr (p, q) (by simp)
  have R₀ := d.dblAct_cls (pre := []) hv (by simpa using hsize) e.symm
  obtain ⟨-, v₀⟩ := d.computes (K := .dbl p q) trivial (pre := []) (post := l) (x := x)
    (by simpa [BlockKind.block] using hv)
  simp only [dblList, BlockKind.shift, BlockKind.out, kindMap, List.map_nil, List.nil_append,
    List.cons_append, List.length_nil] at R₀ v₀
  have L := d.dblAct_cls (pre := []) (p := p) (q := q + 2)
    (post := (p + 1, q + 1) :: l.map (reChord (dblShift p q))) v₀ (by simp; omega) R₀
  have R := d.dblAct_cls (pre := [(p, q + 2)]) (p := p + 1) (q := q + 1)
    (post := l.map (reChord (dblShift p q))) v₀ (by simp; omega) R₀
  refine Subtype.ext (L.trans (Eq.trans ?_ R.symm))
  have e₁ : reChord (dblShift p (q + 2)) (p + 1, q + 1) = (p + 2, q + 2) ∧
      reChord (dblShift (p + 1) (q + 1)) (p, q + 2) = (p, q + 4) := by
    simp only [reChord, dblShift, Prod.mk.injEq]
    split_ifs <;> omega
  simp only [dblList, List.map_cons, List.map_nil, List.nil_append, List.cons_append,
    e₁.1, e₁.2, List.length_nil, List.length_singleton, List.map_map]
  refine d.cls_congr ?_ ?_
  · congr 3
    refine List.map_congr_left fun w hw => ?_
    obtain ⟨g₁, g₂, -⟩ := hv.good.avoid hw
    simp only [Function.comp_apply, reChord, dblShift]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  · have h2 : 2 ≤ (place (A := A) 0 (splitMap d.comul) x).1 := by
      have := place_fst (A := A) (k := 0) (splitMap d.comul) (x := x) (by omega)
      omega
    rw [← place_widen (splitMap d.comul) 1 (x := place 0 (splitMap d.comul) x) (k := 0) (by omega),
      show (place 1 (splitMap d.comul) (place 0 (splitMap d.comul) x)) =
        place 0 (behind 1 (splitMap d.comul)) (place 0 (splitMap d.comul) x) from
          (place_behind (k := 0) (j := 1) _ (by omega)).symm,
      place_place _ _ (by omega), place_place _ _ (by omega), atHead_splitMap, behind_splitMap]
    congr 1
    simp only [splitMap, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h.comul_assoc]

/-- The copies of a doubled chord may exchange their heights. -/
theorem dbl_exchange (h : OpsLaws d) {p q : ℕ} {rest : List Chord} {x : Elem A X} (hpq : p < q)
    (hlen : 1 ≤ x.1)
    (hv : (d.swapData A).Valid ((p, q + 2) :: (p + 1, q + 1) :: rest,
      place 0 (splitMap d.comul) x)) :
    (d.swapData A).Valid ((p + 1, q + 1) :: (p, q + 2) :: rest,
        place 0 (splitMap d.comul) x) ∧
      (d.swapData A).cls ((p, q + 2) :: (p + 1, q + 1) :: rest, place 0 (splitMap d.comul) x) =
        (d.swapData A).cls ((p + 1, q + 1) :: (p, q + 2) :: rest,
          place 0 (splitMap d.comul) x) := by
  have := d.top_exchange hv
  rwa [d.place_split_two _ hlen, h.comul_twist hpq] at this

/-- Crossing the copies at their left ends and at their right ends agree. -/
theorem dbl_twist (h : OpsLaws d) (o : Bool) (p : ℕ) (s : d.St A)
    (hs : (d.layeredOps A).IsLeftEnd s p) :
    (d.layeredOps A).cross o p ((d.layeredOps A).dbl p s) =
      (d.layeredOps A).cross o ((d.layeredOps A).mate s p + 1) ((d.layeredOps A).dbl p s) := by
  obtain ⟨q, l, x, hv, hr, hg, e, hq, e₀⟩ := d.dbl_repr s hs
  have hpq : p < q := hv.good.lt (p, q) (by simp)
  have hlen : 1 ≤ x.1 := d.one_le_len hv
  have hsize : q < 2 * (l.length + 1) := by simpa using hr (p, q) (by simp)
  rw [hq]
  obtain ⟨-, v₀⟩ := d.computes (K := .dbl p q) trivial (pre := []) (post := l) (x := x)
    (by simpa [BlockKind.block] using hv)
  simp only [BlockKind.shift, BlockKind.out, kindMap, List.map_nil, List.nil_append,
    List.cons_append, List.length_nil] at v₀
  obtain ⟨w₀, x₀⟩ := d.dbl_exchange h hpq hlen v₀
  have er : relabel p (p, q + 2) = (p + 1, q + 2) ∧ relabel p (p + 1, q + 1) = (p, q + 1) ∧
      relabel (q + 1) (p, q + 2) = (p, q + 1) ∧
      relabel (q + 1) (p + 1, q + 1) = (p + 1, q + 2) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [relabel, swap_succ_apply, Prod.mk.injEq] <;> split_ifs <;> omega
  have hb : p + 1 < 2 * ((l.map (reChord (dblShift p q))).length + 2) ∧
      q + 1 + 1 < 2 * ((l.map (reChord (dblShift p q))).length + 2) := by
    rw [List.length_map]
    omega
  cases o
  · have L := (d.cross_top_pass (o := false) (j := p) w₀ (Or.inl rfl) (Or.inl rfl)
      (e₀.trans x₀) hb.1).1
    have R := (d.cross_top_pass (o := false) (j := q + 1) v₀ (Or.inr rfl) (Or.inr rfl) e₀ hb.2).1
    rw [er.1, er.2.1] at L
    rw [er.2.2.1, er.2.2.2] at R
    exact Subtype.ext (L.trans R.symm)
  · have L := (d.cross_top_pass (o := true) (j := p) v₀ (Or.inl rfl) (Or.inl rfl) e₀ hb.1).1
    have R := (d.cross_top_pass (o := true) (j := q + 1) w₀ (Or.inr rfl) (Or.inr rfl)
      (e₀.trans x₀) hb.2).1
    rw [er.1, er.2.1] at L
    rw [er.2.2.1, er.2.2.2] at R
    exact Subtype.ext (L.trans R.symm)

/-- An erased chord replaced by a new minimum. -/
theorem cup_erase_val {p q j : ℕ} {s : d.St A} {l : List Chord} {x : Elem A X}
    (hv : (d.swapData A).Valid ((p, q) :: l, x)) (hq : q < 2 * (l.length + 1))
    (e : (d.swapData A).cls ((p, q) :: l, x) = s.1) (hj : j ≤ 2 * l.length) :
    (d.act .cup j (d.eraseAct p s)).1 = (d.swapData A).cls
      ((j, j + 1) :: (l.map (reChord (eraseShift p q))).map (reChord (genShift .cup j)),
        place 0 (removeMap d.counit ≫ insertMap d.unit) x) := by
  have hlen : 1 ≤ x.1 := d.one_le_len hv
  have hm : (d.layeredOps A).mate s p = q := by
    show (d.swapData A).mate s.1 p = q
    rw [← e, SwapData.mate_cls]
    exact (mateIn_left hv.good (u := (p, q)) (by simp)).1
  have hs : (d.layeredOps A).IsLeftEnd s p := by
    refine d.isLeftEnd_of_mate hm (hv.good.lt (p, q) (by simp)) ?_
    show q < (d.swapData A).ends s.1
    rw [← e, SwapData.ends_cls]
    simpa using hq
  obtain ⟨e₁, v₁⟩ := d.computes (K := .erase p q) trivial (pre := []) (post := l) (x := x)
    (by simpa [BlockKind.block] using hv)
  simp only [BlockKind.block, BlockKind.shift, BlockKind.out, kindMap, kindOp, List.map_nil,
    List.nil_append, List.singleton_append, List.length_nil] at e₁ v₁
  have h₁ : (d.eraseAct p s).1 = _ := (d.eraseAct_val hs).trans ((congrArg _ e.symm).trans e₁)
  rw [d.act_val (g := .cup) (by
    rw [h₁, SwapData.ends_cls]
    simpa [Gen.arity] using hj), h₁, d.genOp_cup_top j v₁, place_place _ _ (by omega)]

/-- The copies joined at their left ends. -/
theorem dbl_cap_left (h : OpsLaws d) (p : ℕ) (s : d.St A)
    (hs : (d.layeredOps A).IsLeftEnd s p) :
    (d.layeredOps A).cap p ((d.layeredOps A).dbl p s) =
      (d.layeredOps A).cup ((d.layeredOps A).mate s p - 1) ((d.layeredOps A).erase p s) := by
  obtain ⟨q, l, x, hv, hr, hg, e, hq, e₀⟩ := d.dbl_repr s hs
  have hpq : p < q := hv.good.lt (p, q) (by simp)
  have hlen : 1 ≤ x.1 := d.one_le_len hv
  have hsize : q < 2 * (l.length + 1) := by simpa using hr (p, q) (by simp)
  rw [hq]
  have R := d.cup_erase_val (j := q - 1) hv hsize e (by omega)
  obtain ⟨-, v₀⟩ := d.computes (K := .dbl p q) trivial (pre := []) (post := l) (x := x)
    (by simpa [BlockKind.block] using hv)
  simp only [BlockKind.shift, BlockKind.out, kindMap, List.map_nil, List.nil_append,
    List.cons_append, List.length_nil] at v₀
  have L : (d.act .cap p (d.dblAct p s)).1 = _ :=
    (d.act_val (g := .cap) (by
      rw [e₀, SwapData.ends_cls]
      simp [Gen.arity]
      omega)).trans ((congrArg _ e₀).trans
        (d.genOp_merge_cls (Or.inl rfl) (Or.inl rfl) (pre := []) v₀))
  refine Subtype.ext (L.trans (Eq.trans ?_ R.symm))
  have ej : reChord (genShift .cap p) (joinChord p (p, q + 2) (p + 1, q + 1)) =
      (q - 1, q - 1 + 1) := by
    simp only [joinChord, farEnd, if_true, reChord, genShift, Gen.arity, Gen.coarity]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.nil_append, List.length_nil, ej, List.map_map]
  refine d.cls_congr ?_ ?_
  · congr 1
    refine List.map_congr_left fun w hw => ?_
    obtain ⟨g₁, g₂, -⟩ := hv.good.avoid hw
    simp only [Function.comp_apply, reChord, dblShift, eraseShift, genShift, Gen.arity,
      Gen.coarity]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  · rw [place_place _ _ (by omega)]
    congr 1
    simp only [insertMap, removeMap, splitMap, joinMap, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h.comul_merge_left hpq]
    exact (Category.assoc _ _ _).symm

/-- The copies joined at their right ends. -/
theorem dbl_cap_right (h : OpsLaws d) (p : ℕ) (s : d.St A)
    (hs : (d.layeredOps A).IsLeftEnd s p) :
    (d.layeredOps A).cap ((d.layeredOps A).mate s p + 1) ((d.layeredOps A).dbl p s) =
      (d.layeredOps A).cup p ((d.layeredOps A).erase p s) := by
  obtain ⟨q, l, x, hv, hr, hg, e, hq, e₀⟩ := d.dbl_repr s hs
  have hpq : p < q := hv.good.lt (p, q) (by simp)
  have hlen : 1 ≤ x.1 := d.one_le_len hv
  have hsize : q < 2 * (l.length + 1) := by simpa using hr (p, q) (by simp)
  rw [hq]
  have R := d.cup_erase_val (j := p) hv hsize e (by omega)
  obtain ⟨-, v₀⟩ := d.computes (K := .dbl p q) trivial (pre := []) (post := l) (x := x)
    (by simpa [BlockKind.block] using hv)
  simp only [BlockKind.shift, BlockKind.out, kindMap, List.map_nil, List.nil_append,
    List.cons_append, List.length_nil] at v₀
  obtain ⟨w₀, x₀⟩ := d.top_exchange v₀
  have L : (d.act .cap (q + 1) (d.dblAct p s)).1 = _ :=
    (d.act_val (g := .cap) (by
      rw [e₀, SwapData.ends_cls]
      simp [Gen.arity]
      omega)).trans ((congrArg _ (e₀.trans x₀)).trans
        (d.genOp_merge_cls (Or.inr rfl) (Or.inr rfl) (pre := []) w₀))
  refine Subtype.ext (L.trans (Eq.trans ?_ R.symm))
  have ej : reChord (genShift .cap (q + 1)) (joinChord (q + 1) (p + 1, q + 1) (p, q + 2)) =
      (p, p + 1) := by
    simp only [joinChord, farEnd, reChord, genShift, Gen.arity, Gen.coarity]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_nil, List.nil_append, List.length_nil, ej, List.map_map]
  refine d.cls_congr ?_ ?_
  · congr 1
    refine List.map_congr_left fun w hw => ?_
    obtain ⟨g₁, g₂, -⟩ := hv.good.avoid hw
    simp only [Function.comp_apply, reChord, dblShift, eraseShift, genShift, Gen.arity,
      Gen.coarity]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  · rw [d.place_split_two _ hlen, place_place _ _ (by omega)]
    congr 1
    simp only [insertMap, removeMap, splitMap, joinMap, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h.comul_merge_right hpq]
    exact (Category.assoc _ _ _).symm

/-- The inner copy of a doubled chord with neighbouring ends closed. -/
theorem dbl_close (h : OpsLaws d) (p : ℕ) (s : d.St A) (hp : p + 1 < (d.layeredOps A).size s)
    (hm : (d.layeredOps A).mate s p = p + 1) :
    (d.layeredOps A).cap (p + 1) ((d.layeredOps A).dbl p s) =
      (d.layeredOps A).cup p ((d.layeredOps A).cap p s) := by
  obtain ⟨q, l, x, hv, hr, hg, e, hq, e₀⟩ := d.dbl_repr s (d.isLeftEnd_of_mate hm (by omega) hp)
  obtain rfl : q = p + 1 := hq.symm.trans hm
  have hlen : 1 ≤ x.1 := d.one_le_len hv
  have hsize : p + 1 < 2 * (l.length + 1) := by simpa using hr (p, p + 1) (by simp)
  obtain ⟨-, v₀⟩ := d.computes (K := .dbl p (p + 1)) trivial (pre := []) (post := l) (x := x)
    (by simpa [BlockKind.block] using hv)
  simp only [BlockKind.shift, BlockKind.out, kindMap, List.map_nil, List.nil_append,
    List.cons_append, List.length_nil] at v₀
  have L : (d.act .cap (p + 1) (d.dblAct p s)).1 = _ :=
    (d.act_val (g := .cap) (by
      rw [e₀, SwapData.ends_cls]
      simp [Gen.arity]
      omega)).trans ((congrArg _ e₀).trans
        (d.genOp_close_cls (pre := [(p, p + 1 + 2)]) v₀))
  have R₁ : (d.act .cap p s).1 = _ :=
    (d.act_val (g := .cap) (by
      rw [← e, SwapData.ends_cls]
      simp [Gen.arity]
      omega)).trans ((congrArg _ e.symm).trans (d.genOp_close_cls (pre := []) hv))
  obtain ⟨-, v₁⟩ := d.computes (K := .close p) trivial (pre := []) (post := l) (x := x)
    (by simpa [BlockKind.block] using hv)
  simp only [BlockKind.shift, BlockKind.out, kindMap, List.map_nil, List.nil_append,
    List.length_nil] at v₁
  have R : (d.act .cup p (d.act .cap p s)).1 = _ :=
    (d.act_val (g := .cup) (by
      rw [R₁, SwapData.ends_cls]
      simp [Gen.arity]
      omega)).trans ((congrArg _ R₁).trans (d.genOp_cup_top p v₁))
  refine Subtype.ext (L.trans (Eq.trans ?_ R.symm))
  have eo : reChord (genShift .cap (p + 1)) (p, p + 1 + 2) = (p, p + 1) := by
    simp only [reChord, genShift, Gen.arity, Gen.coarity]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  simp only [List.map_cons, List.map_nil, eo, List.singleton_append, List.nil_append,
    List.length_singleton, List.length_nil, List.map_map]
  refine d.cls_congr ?_ ?_
  · congr 1
    refine List.map_congr_left fun w hw => ?_
    obtain ⟨g₁, g₂, -⟩ := hv.good.avoid hw
    simp only [Function.comp_apply, reChord, dblShift, genShift, Gen.arity, Gen.coarity]
    refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega
  · rw [show place 1 (removeMap d.close) (place 0 (splitMap d.comul) x) =
        place 0 (behind 1 (removeMap d.close)) (place 0 (splitMap d.comul) x) from
          (place_behind (k := 0) (j := 1) _ (by
            have := place_fst (A := A) (k := 0) (splitMap d.comul) (x := x) (by omega)
            omega)).symm,
      place_place _ _ (by omega), place_place _ _ (by omega), behind_removeMap]
    congr 1
    simp only [insertMap, removeMap, splitMap, Category.assoc, Iso.inv_hom_id_assoc]
    rw [reassoc_of% h.comul_close]
    exact (Category.assoc _ _ _).symm

end OpsData

end HandleCalculus.FreeBP
