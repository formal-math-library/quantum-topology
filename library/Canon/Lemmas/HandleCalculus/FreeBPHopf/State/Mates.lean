/-
The ends and mates after an operation on layered states.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Operations

/-!
# Numbers of ends and mates after operations

Representatives of the values of the operations, and the laws of `size` and `mate` read off them.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- The value of an operation of new chords on a layout. -/
theorem genOp_cup_cls (i : ℕ) {pre post : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (pre ++ post, x)) :
    d.genOp .cup i ((d.swapData A).cls (pre ++ post, x)) =
      (d.swapData A).cls (pre.map (reChord (genShift .cup i)) ++
        (i, i + 1) :: post.map (reChord (genShift .cup i)),
        place pre.length (insertMap d.unit) x) :=
  d.insert_cls d.unit_exch i hx

/-- The value of an operation of new integral chords on a layout. -/
theorem genOp_lam_cls (i : ℕ) {pre post : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (pre ++ post, x)) :
    d.genOp .lam i ((d.swapData A).cls (pre ++ post, x)) =
      (d.swapData A).cls (pre.map (reChord (genShift .cup i)) ++
        (i, i + 1) :: post.map (reChord (genShift .cup i)),
        place pre.length (insertMap d.integral) x) :=
  d.insert_cls d.integral_exch i hx

/-- A maximum at a chord with neighbouring ends. -/
theorem genOp_close_cls {i : ℕ} {pre post : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (pre ++ (i, i + 1) :: post, x)) :
    d.genOp .cap i ((d.swapData A).cls (pre ++ (i, i + 1) :: post, x)) =
      (d.swapData A).cls (pre.map (reChord (genShift .cap i)) ++
        post.map (reChord (genShift .cap i)), place pre.length (removeMap d.close) x) := by
  simp only [genOp]
  rw [if_pos, d.remove_cls i hx]
  rw [SwapData.mate_cls]
  exact (mateIn_left hx.good (u := (i, i + 1)) (by simp)).1

/-- A maximum at the ends of two chords, the one at the left higher. -/
theorem genOp_merge_cls {i : ℕ} {a b : Chord} (ha : Has a i) (hb : Has b (i + 1))
    {pre post : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (pre ++ a :: b :: post, x)) :
    d.genOp .cap i ((d.swapData A).cls (pre ++ a :: b :: post, x)) =
      (d.swapData A).cls (pre.map (reChord (genShift .cap i)) ++
        reChord (genShift .cap i) (joinChord i a b) :: post.map (reChord (genShift .cap i)),
        place pre.length (joinMap (d.merge i a b)) x) := by
  have hne : a ≠ b := fun e => by
    have := hx.good.nodup
    simp [List.nodup_append, e] at this
  simp only [genOp]
  rw [if_neg, d.merge_cls ha hb hx]
  rw [SwapData.mate_cls, mateIn_of_mem hx.good (u := a) (by simp) ha]
  intro e
  have hab : IsPair a b := hx.good.isPair (by simp) (by simp) hne
  obtain ⟨-, -, -, h, -⟩ := farEnd_spec hab ha hb
  exact h.2 e

/-- A new chord on top. -/
theorem genOp_cup_top (i : ℕ) {l : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (l, x)) :
    d.genOp .cup i ((d.swapData A).cls (l, x)) =
      (d.swapData A).cls ((i, i + 1) :: l.map (reChord (genShift .cup i)),
        place 0 (insertMap d.unit) x) :=
  d.genOp_cup_cls i (pre := []) hx

/-- A new integral chord on top. -/
theorem genOp_lam_top (i : ℕ) {l : List Chord} {x : Elem A X}
    (hx : (d.swapData A).Valid (l, x)) :
    d.genOp .lam i ((d.swapData A).cls (l, x)) =
      (d.swapData A).cls ((i, i + 1) :: l.map (reChord (genShift .cup i)),
        place 0 (insertMap d.integral) x) :=
  d.genOp_lam_cls i (pre := []) hx

/-- A maximum, read with its chords on top. -/
theorem cap_repr {i : ℕ} (s : d.St A) (hi : i + 1 < (d.swapData A).ends s.1) :
    (∃ l x, (d.swapData A).Valid ((i, i + 1) :: l, x) ∧ Ranged ((i, i + 1) :: l) ∧
      (d.swapData A).cls ((i, i + 1) :: l, x) = s.1 ∧ (d.act .cap i s).1 =
        (d.swapData A).cls (l.map (reChord (genShift .cap i)),
          place 0 (removeMap d.close) x)) ∨
    (∃ a b l x, (d.swapData A).Valid (a :: b :: l, x) ∧ Ranged (a :: b :: l) ∧
      Has a i ∧ Has b (i + 1) ∧ Good (reChord (genShift .cap i) (joinChord i a b) ::
        l.map (reChord (genShift .cap i))) ∧
      (d.swapData A).cls (a :: b :: l, x) = s.1 ∧ (d.act .cap i s).1 =
        (d.swapData A).cls (reChord (genShift .cap i) (joinChord i a b) ::
          l.map (reChord (genShift .cap i)), place 0 (joinMap (d.merge i a b)) x)) := by
  rw [d.act_val (show i + Gen.cap.arity ≤ _ from hi)]
  by_cases hm : (d.swapData A).mate s.1 i = i + 1
  · obtain ⟨u, l, x, hv, hr, e, hu⟩ := s.2.front (show i < _ by omega)
    rw [← e, SwapData.mate_cls, mateIn_of_mem hv.good (by simp) hu] at hm
    obtain rfl : u = (i, i + 1) := by
      have := hv.good.lt u (by simp)
      unfold farEnd Has at *
      refine Prod.ext ?_ ?_ <;> split_ifs at hm <;> simp only <;> omega
    exact Or.inl ⟨l, x, hv, hr, e, e ▸ d.genOp_close_cls (pre := []) hv⟩
  · obtain ⟨a, b, l, x, hv, hr, e, ha, hb⟩ :=
      s.2.front₂ (show i < _ by omega) hi (Nat.ne_of_lt (Nat.lt_succ_self i)) hm
    exact Or.inr ⟨a, b, l, x, hv, hr, ha, hb, (d.fits_merge (A := A) hv.good ha hb).good, e,
      e ▸ d.genOp_merge_cls ha hb (pre := []) hv⟩

/-- The chord with left end `p`, read on top. -/
theorem left_repr {p : ℕ} (s : d.St A) (h : (d.layeredOps A).IsLeftEnd s p) :
    ∃ r l x, (d.swapData A).Valid ((p, r) :: l, x) ∧ Ranged ((p, r) :: l) ∧ p < r ∧
      (d.swapData A).cls ((p, r) :: l, x) = s.1 ∧ (d.layeredOps A).mate s p = r := by
  obtain ⟨u, l, x, hv, hr, e, hu⟩ := s.2.front (show p < _ from Nat.lt_trans h.1 h.2)
  obtain ⟨p', r⟩ := u
  have hlt : p' < r := hv.good.lt (p', r) (by simp)
  have hp : p < (d.swapData A).mate s.1 p := h.1
  rw [← e, SwapData.mate_cls, mateIn_of_mem hv.good (by simp) hu] at hp
  obtain rfl : p' = p := by
    unfold farEnd Has at *
    simp only at *
    split_ifs at hp <;> omega
  refine ⟨r, l, x, hv, hr, hlt, e, ?_⟩
  show (d.swapData A).mate s.1 p' = r
  rw [← e, SwapData.mate_cls]
  exact (mateIn_left hv.good (u := (p', r)) (by simp)).1

/-- A doubling, with its chord on top. -/
theorem dbl_repr {p : ℕ} (s : d.St A) (h : (d.layeredOps A).IsLeftEnd s p) :
    ∃ r l x, (d.swapData A).Valid ((p, r) :: l, x) ∧ Ranged ((p, r) :: l) ∧
      Good ((p, r + 2) :: (p + 1, r + 1) :: l.map (reChord (dblShift p r))) ∧
      (d.swapData A).cls ((p, r) :: l, x) = s.1 ∧ (d.layeredOps A).mate s p = r ∧
      (d.dblAct p s).1 = (d.swapData A).cls
        ((p, r + 2) :: (p + 1, r + 1) :: l.map (reChord (dblShift p r)),
          place 0 (splitMap d.comul) x) := by
  obtain ⟨r, l, x, hv, hr, -, e, hm⟩ := d.left_repr s h
  refine ⟨r, l, x, hv, hr, (d.fits_double (A := A) hv.good).good, e, hm, ?_⟩
  rw [d.dblAct_val h, ← e]
  exact d.double_cls (pre := []) hv

/-- An erasing, with its chord on top. -/
theorem erase_repr {p : ℕ} (s : d.St A) (h : (d.layeredOps A).IsLeftEnd s p) :
    ∃ r l x, (d.swapData A).Valid ((p, r) :: l, x) ∧ Ranged ((p, r) :: l) ∧
      Good (l.map (reChord (eraseShift p r))) ∧
      (d.swapData A).cls ((p, r) :: l, x) = s.1 ∧ (d.layeredOps A).mate s p = r ∧
      (d.eraseAct p s).1 = (d.swapData A).cls
        (l.map (reChord (eraseShift p r)), place 0 (removeMap d.counit) x) := by
  obtain ⟨r, l, x, hv, hr, -, e, hm⟩ := d.left_repr s h
  refine ⟨r, l, x, hv, hr, (d.fits_erase (A := A) hv.good).good, e, hm, ?_⟩
  rw [d.eraseAct_val h, ← e]
  exact d.erase_cls (pre := []) hv

/-- Mates lie among the ends and form a fixed-point-free involution. -/
theorem mate_spec (s : d.St A) {x : ℕ} (hx : x < (d.layeredOps A).size s) :
    (d.layeredOps A).mate s x < (d.layeredOps A).size s ∧
      (d.layeredOps A).mate s ((d.layeredOps A).mate s x) = x ∧
      (d.layeredOps A).mate s x ≠ x := by
  obtain ⟨q, l, y, hv, hr, rfl⟩ := s
  exact hr.mateIn_spec hv.good hx

/-- The number of ends after an operation of a generator. -/
theorem size_act (g : Gen) (i : ℕ) (s : d.St A) (hi : i + g.arity ≤ (d.layeredOps A).size s) :
    (d.layeredOps A).size ((d.layeredOps A).act g i s) =
      (d.layeredOps A).size s + g.coarity - g.arity := by
  show (d.swapData A).ends (d.act g i s).1 = (d.swapData A).ends s.1 + _ - _
  cases g with
  | cap =>
    rcases d.cap_repr s hi with ⟨l, x, -, -, e, e'⟩ | ⟨a, b, l, x, -, -, -, -, -, e, e'⟩ <;>
      rw [← e, e', SwapData.ends_cls, SwapData.ends_cls] <;>
      simp [Gen.arity, Gen.coarity] <;> omega
  | cross o =>
    rw [d.act_val hi]
    obtain ⟨q, l, x, hv, hr, rfl⟩ := s
    simp only [genOp, Gen.arity, Gen.coarity, Nat.add_sub_cancel]
    rw [← (d.swapData A).cls_sorted (key := posKey [upper o i, lower o i]) hv,
      (d.swapData A).cross_cls (SwapData.valid_sorted _ hv) (SwapData.upperFirst_sorted _ hv)]
    generalize (d.swapData A).sorted (posKey [upper o i, lower o i]) (l, x) = t
    obtain ⟨t, z⟩ := t
    unfold SwapData.crossRaw
    split_ifs <;> simp [SwapData.ends_cls]
  | cup =>
    rw [d.act_val hi]
    obtain ⟨l, x, hv, hr, e⟩ := s.2
    rw [← e, d.genOp_cup_top i hv]
    simp [SwapData.ends_cls, Gen.arity, Gen.coarity]
    omega
  | lam =>
    rw [d.act_val hi]
    obtain ⟨l, x, hv, hr, e⟩ := s.2
    rw [← e, d.genOp_lam_top i hv]
    simp [SwapData.ends_cls, Gen.arity, Gen.coarity]
    omega

/-- Doubling adds two ends. -/
theorem size_dbl (p : ℕ) (s : d.St A) (h : (d.layeredOps A).IsLeftEnd s p) :
    (d.layeredOps A).size ((d.layeredOps A).dbl p s) = (d.layeredOps A).size s + 2 := by
  obtain ⟨r, l, x, -, -, -, e, -, e'⟩ := d.dbl_repr s h
  show (d.swapData A).ends (d.dblAct p s).1 = (d.swapData A).ends s.1 + 2
  rw [← e, e']
  simp [SwapData.ends_cls]
  omega

/-- Erasing removes two ends. -/
theorem size_erase (p : ℕ) (s : d.St A) (h : (d.layeredOps A).IsLeftEnd s p) :
    (d.layeredOps A).size ((d.layeredOps A).erase p s) = (d.layeredOps A).size s - 2 := by
  obtain ⟨r, l, x, -, -, -, e, -, e'⟩ := d.erase_repr s h
  show (d.swapData A).ends (d.eraseAct p s).1 = (d.swapData A).ends s.1 - 2
  rw [← e, e']
  simp [SwapData.ends_cls]
  omega

/-- A crossing exchanges the mates of its positions. -/
theorem mate_cross (o : Bool) (i : ℕ) (s : d.St A) (x : ℕ)
    (hi : i + 1 < (d.layeredOps A).size s) (hx : x < (d.layeredOps A).size s) :
    (d.layeredOps A).mate ((d.layeredOps A).cross o i s) (Equiv.swap i (i + 1) x) =
      Equiv.swap i (i + 1) ((d.layeredOps A).mate s x) := by
  show (d.swapData A).mate (d.act (.cross o) i s).1 _ = _
  rw [d.act_val (show i + (Gen.cross o).arity ≤ _ from hi)]
  obtain ⟨q, l₀, y₀, hv₀, hr₀, rfl⟩ := s
  simp only [genOp, layeredOps]
  rw [← (d.swapData A).cls_sorted (key := posKey [upper o i, lower o i]) hv₀]
  have hv := (d.swapData A).valid_sorted (key := posKey [upper o i, lower o i]) hv₀
  have hu := (d.swapData A).upperFirst_sorted (o := o) (i := i) hv₀
  have hp : ((d.swapData A).sorted (posKey [upper o i, lower o i]) (l₀, y₀)).1.Perm l₀ :=
    (d.swapData A).sort_perm _ 0 l₀ y₀
  generalize (d.swapData A).sorted (posKey [upper o i, lower o i]) (l₀, y₀) = t at hv hu hp
  obtain ⟨l, y⟩ := t
  obtain ⟨u, hul, hux⟩ := (hr₀.of_perm hp.symm).exists_has hv.good
    (show x < 2 * l.length by rw [hp.length_eq]; exact hx)
  rw [(d.swapData A).cross_cls hv hu]
  by_cases hn : (i, i + 1) ∈ l
  · simp only [SwapData.crossRaw, if_pos hn, SwapData.mate_cls]
    obtain ⟨h₁, h₂⟩ := mateIn_left hv.good hn
    by_cases hxi : u = (i, i + 1)
    · subst hxi
      rcases hux with rfl | rfl
      · simp only at h₁ h₂ ⊢
        rw [h₁, Equiv.swap_apply_left, Equiv.swap_apply_right, h₂]
      · simp only at h₁ h₂ ⊢
        rw [h₂, Equiv.swap_apply_left, Equiv.swap_apply_right, h₁]
    · have hap := (hv.good.isPair hul hn hxi).apart
      have hlt := hv.good.lt u hul
      obtain ⟨h₃, h₄⟩ := mateIn_left hv.good hul
      rcases hux with rfl | rfl <;> simp only [ChordApart] at hap
      · rw [h₃, Equiv.swap_apply_of_ne_of_ne hap.1 hap.2.1, h₃,
          Equiv.swap_apply_of_ne_of_ne hap.2.2.1 hap.2.2.2]
      · rw [h₄, Equiv.swap_apply_of_ne_of_ne hap.2.2.1 hap.2.2.2, h₄,
          Equiv.swap_apply_of_ne_of_ne hap.1 hap.2.1]
  · simp only [SwapData.crossRaw, if_neg hn, SwapData.mate_cls]
    exact mateIn_reChord hv.good (good_relabel hv.good hn) hul
      (List.mem_map.2 ⟨u, hul, rfl⟩) hux

/-- A chord of a layout which misses the ends of the top chord. -/
theorem mem_rest_of_avoid {a : Chord} {l : List Chord} (hr : Ranged (a :: l)) (hl : Good (a :: l))
    {x : ℕ} (hx : x < 2 * (a :: l).length) (h : ¬ Has a x) : ∃ u ∈ l, Has u x := by
  obtain ⟨u, hu, hux⟩ := hr.exists_has hl hx
  rcases List.mem_cons.1 hu with rfl | hu
  · exact absurd hux h
  · exact ⟨u, hu, hux⟩

/-- The mate of an end outside an operation. -/
theorem mate_act_apart (g : Gen) (i : ℕ) (s : d.St A) (x : ℕ)
    (hi : i + g.arity ≤ (d.layeredOps A).size s) (hx : x < (d.layeredOps A).size s)
    (hap : Apart g i x ((d.layeredOps A).mate s x)) :
    (d.layeredOps A).mate ((d.layeredOps A).act g i s) (genShift g i x) =
      genShift g i ((d.layeredOps A).mate s x) := by
  show (d.swapData A).mate (d.act g i s).1 (genShift g i x) =
    genShift g i ((d.swapData A).mate s.1 x)
  cases g with
  | cross o =>
    obtain ⟨h₁, h₂⟩ := hap
    simp only [Gen.arity] at h₁ h₂ hi
    have e := d.mate_cross o i s x hi hx
    rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)] at e
    simp only [genShift, Gen.arity, Gen.coarity, Nat.add_sub_cancel, ite_self]
    exact e
  | cup =>
    rw [d.act_val hi]
    obtain ⟨l, y, hv, hr, e⟩ := s.2
    obtain ⟨u, hu, hux⟩ := hr.exists_has hv.good
      (show x < 2 * l.length by rw [← SwapData.ends_cls _ l y, e]; exact hx)
    rw [← e, d.genOp_cup_top i hv, SwapData.mate_cls, SwapData.mate_cls]
    exact mateIn_reChord hv.good (d.fits_insert (A := A) d.unit_exch i hv.good).good hu
      (List.mem_cons_of_mem _ (List.mem_map.2 ⟨u, hu, rfl⟩)) hux
  | lam =>
    rw [d.act_val hi]
    obtain ⟨l, y, hv, hr, e⟩ := s.2
    obtain ⟨u, hu, hux⟩ := hr.exists_has hv.good
      (show x < 2 * l.length by rw [← SwapData.ends_cls _ l y, e]; exact hx)
    rw [← e, d.genOp_lam_top i hv, SwapData.mate_cls, SwapData.mate_cls]
    exact mateIn_reChord hv.good (d.fits_insert (A := A) d.integral_exch i hv.good).good hu
      (List.mem_cons_of_mem _ (List.mem_map.2 ⟨u, hu, rfl⟩)) hux
  | cap =>
    obtain ⟨h₁, h₂⟩ := hap
    change _ ∨ _ at h₁ h₂
    change x < (d.swapData A).ends s.1 at hx
    change (d.swapData A).mate s.1 x < i ∨ i + Gen.cap.arity ≤ (d.swapData A).mate s.1 x at h₂
    simp only [Gen.arity] at h₁ h₂
    rcases d.cap_repr s hi with ⟨l, y, hv, hr, e, e'⟩ | ⟨a, b, l, y, hv, hr, ha, hb, hg, e, e'⟩
    · rw [← e, SwapData.ends_cls] at hx
      obtain ⟨u, hu, hux⟩ := mem_rest_of_avoid hr hv.good hx (by simp [Has]; omega)
      rw [← e, e', SwapData.mate_cls, SwapData.mate_cls]
      exact mateIn_reChord hv.good (d.fits_remove (A := A) i hv.good).good
        (List.mem_cons_of_mem _ hu) (List.mem_map.2 ⟨u, hu, rfl⟩) hux
    · rw [← e, SwapData.ends_cls] at hx
      rw [← e, SwapData.mate_cls] at h₂
      rw [← e, e', SwapData.mate_cls, SwapData.mate_cls]
      obtain ⟨u, hu, hux⟩ := hr.exists_has hv.good hx
      have hua : u ≠ a := by
        rintro rfl
        rw [mateIn_of_mem hv.good hu hux] at h₂
        have := hv.good.lt u hu
        unfold farEnd Has at *
        split_ifs at h₂ <;> omega
      have hub : u ≠ b := by
        rintro rfl
        rw [mateIn_of_mem hv.good hu hux] at h₂
        have := hv.good.lt u hu
        unfold farEnd Has at *
        split_ifs at h₂ <;> omega
      simp only [List.mem_cons, hua, hub, false_or] at hu
      exact mateIn_reChord hv.good hg (by simp [hu])
        (List.mem_cons_of_mem _ (List.mem_map.2 ⟨u, hu, rfl⟩)) hux

/-- The ends of a new chord are mates. -/
theorem mate_cup (i : ℕ) (s : d.St A) (hi : i ≤ (d.layeredOps A).size s) :
    (d.layeredOps A).mate ((d.layeredOps A).cup i s) i = i + 1 ∧
      (d.layeredOps A).mate ((d.layeredOps A).lam i s) i = i + 1 := by
  show (d.swapData A).mate (d.act .cup i s).1 i = i + 1 ∧
    (d.swapData A).mate (d.act .lam i s).1 i = i + 1
  rw [d.act_val (g := .cup) hi, d.act_val (g := .lam) hi]
  obtain ⟨l, y, hv, hr, e⟩ := s.2
  rw [← e, d.genOp_cup_top i hv, d.genOp_lam_top i hv, SwapData.mate_cls]
  exact ⟨(mateIn_left (d.fits_insert (A := A) d.unit_exch i hv.good).good
      (List.mem_cons_self (a := (i, i + 1)))).1,
    (mateIn_left (d.fits_insert (A := A) d.integral_exch i hv.good).good
      (List.mem_cons_self (a := (i, i + 1)))).1⟩

/-- Joining makes the far ends mates. -/
theorem mate_cap (i : ℕ) (s : d.St A) (hi : i + 1 < (d.layeredOps A).size s)
    (hm : (d.layeredOps A).mate s i ≠ i + 1) :
    (d.layeredOps A).mate ((d.layeredOps A).cap i s)
        (genShift .cap i ((d.layeredOps A).mate s i)) =
      genShift .cap i ((d.layeredOps A).mate s (i + 1)) := by
  change (d.swapData A).mate s.1 i ≠ i + 1 at hm
  show (d.swapData A).mate (d.act .cap i s).1
      (genShift .cap i ((d.swapData A).mate s.1 i)) =
    genShift .cap i ((d.swapData A).mate s.1 (i + 1))
  rcases d.cap_repr s hi with ⟨l, y, hv, hr, e, e'⟩ | ⟨a, b, l, y, hv, hr, ha, hb, hg, e, e'⟩
  · rw [← e, SwapData.mate_cls] at hm
    exact absurd (mateIn_left hv.good (u := (i, i + 1)) (by simp)).1 hm
  · rw [← e, e', SwapData.mate_cls, SwapData.mate_cls, SwapData.mate_cls,
      mateIn_of_mem hv.good (u := a) (by simp) ha, mateIn_of_mem hv.good (u := b) (by simp) hb]
    obtain ⟨h₁, h₂⟩ := mateIn_left hg (List.mem_cons_self)
    simp only [reChord, joinChord] at h₁ h₂
    rcases le_total (farEnd a i) (farEnd b (i + 1)) with h | h
    · rw [min_eq_left h, max_eq_right h] at h₁
      simpa [reChord, joinChord, min_eq_left h, max_eq_right h] using h₁
    · rw [min_eq_right h, max_eq_left h] at h₂
      simpa [reChord, joinChord, min_eq_right h, max_eq_left h] using h₂

/-- The mates after a doubling. -/
theorem mate_dbl (p : ℕ) (s : d.St A) (h : (d.layeredOps A).IsLeftEnd s p) :
    (d.layeredOps A).mate ((d.layeredOps A).dbl p s) p = (d.layeredOps A).mate s p + 2 ∧
      (d.layeredOps A).mate ((d.layeredOps A).dbl p s) (p + 1) =
        (d.layeredOps A).mate s p + 1 ∧
      ∀ x < (d.layeredOps A).size s, x ≠ p → x ≠ (d.layeredOps A).mate s p →
        (d.layeredOps A).mate ((d.layeredOps A).dbl p s)
            (dblShift p ((d.layeredOps A).mate s p) x) =
          dblShift p ((d.layeredOps A).mate s p) ((d.layeredOps A).mate s x) := by
  obtain ⟨r, l, y, hv, hr, hg, e, hm, e'⟩ := d.dbl_repr s h
  rw [hm]
  show (d.swapData A).mate (d.dblAct p s).1 p = _ ∧
    (d.swapData A).mate (d.dblAct p s).1 (p + 1) = _ ∧ ∀ x < (d.swapData A).ends s.1, _ → _ →
      (d.swapData A).mate (d.dblAct p s).1 _ = dblShift p r ((d.swapData A).mate s.1 x)
  rw [e', ← e]
  simp only [SwapData.mate_cls, SwapData.ends_cls]
  refine ⟨(mateIn_left hg (u := (p, r + 2)) (by simp)).1,
    (mateIn_left hg (u := (p + 1, r + 1)) (by simp)).1, fun x hx hp hq => ?_⟩
  obtain ⟨u, hu, hux⟩ := mem_rest_of_avoid hr hv.good hx (by simp [Has]; omega)
  exact mateIn_reChord hv.good hg (List.mem_cons_of_mem _ hu)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨u, hu, rfl⟩))) hux

/-- The mates after an erasing. -/
theorem mate_erase (p : ℕ) (s : d.St A) (h : (d.layeredOps A).IsLeftEnd s p) :
    ∀ x < (d.layeredOps A).size s, x ≠ p → x ≠ (d.layeredOps A).mate s p →
      (d.layeredOps A).mate ((d.layeredOps A).erase p s)
          (eraseShift p ((d.layeredOps A).mate s p) x) =
        eraseShift p ((d.layeredOps A).mate s p) ((d.layeredOps A).mate s x) := by
  obtain ⟨r, l, y, hv, hr, hg, e, hm, e'⟩ := d.erase_repr s h
  rw [hm]
  show ∀ x < (d.swapData A).ends s.1, _ → _ →
    (d.swapData A).mate (d.eraseAct p s).1 _ = eraseShift p r ((d.swapData A).mate s.1 x)
  rw [e', ← e]
  simp only [SwapData.mate_cls, SwapData.ends_cls]
  intro x hx hp hq
  obtain ⟨u, hu, hux⟩ := mem_rest_of_avoid hr hv.good hx (by simp [Has]; omega)
  exact mateIn_reChord hv.good hg (List.mem_cons_of_mem _ hu) (List.mem_map.2 ⟨u, hu, rfl⟩) hux

end OpsData

end HandleCalculus.FreeBP
