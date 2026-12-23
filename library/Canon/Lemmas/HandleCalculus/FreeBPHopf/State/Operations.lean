/-
The operations on layered states over a fixed source.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Layout

/-!
# The operations on layered states

* `HandleCalculus.FreeBP.OpsData.St`: the states with all positions below their number of ends.
* `HandleCalculus.FreeBP.OpsData.layeredOps`: crossings, new chords, closings and joins, doublings
  and erasures as operations on layered states.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

namespace SwapData

variable {E : Type*} {S : SwapData E}

/-- A full state read with the chord at a given position on top. -/
theorem IsFull.front {q : S.State} (h : S.IsFull q) {p : ℕ} (hp : p < S.ends q) :
    ∃ u rest x, S.Valid (u :: rest, x) ∧ Ranged (u :: rest) ∧
      S.cls (u :: rest, x) = q ∧ Has u p := by
  obtain ⟨l, x, hv, hr, rfl⟩ := h
  obtain ⟨u, hu, hp⟩ := hr.exists_has hv.good hp
  obtain ⟨y, hy, e⟩ := S.exists_cls_perm (List.perm_cons_erase hu) [] (x := x) hv
  exact ⟨u, _, y, hy, hr.of_perm (List.perm_cons_erase hu), e, hp⟩

/-- A full state read with the two chords at given positions on top. -/
theorem IsFull.front₂ {q : S.State} (h : S.IsFull q) {p r : ℕ} (hp : p < S.ends q)
    (hr : r < S.ends q) (hne : p ≠ r) (hm : S.mate q p ≠ r) :
    ∃ u v rest x, S.Valid (u :: v :: rest, x) ∧ Ranged (u :: v :: rest) ∧
      S.cls (u :: v :: rest, x) = q ∧ Has u p ∧ Has v r := by
  obtain ⟨u, t, x, hv, hR, rfl, hup⟩ := h.front hp
  obtain ⟨v, hvm, hvr⟩ := hR.exists_has hv.good hr
  have hvt : v ∈ t := by
    rcases List.mem_cons.1 hvm with rfl | hvt
    · refine absurd ?_ hm
      rw [mate_cls, mateIn_of_mem hv.good (by simp) hup]
      unfold farEnd Has at *
      split_ifs <;> omega
    · exact hvt
  have e₀ : (u :: t).Perm (u :: v :: t.erase v) := (List.perm_cons_erase hvt).cons u
  obtain ⟨y, hy, e⟩ := S.exists_cls_perm e₀ [] (x := x) hv
  exact ⟨u, v, _, y, hy, hR.of_perm e₀, e, hup, hvr⟩

end SwapData

/-- A renamed chord ends below a bound. -/
theorem ranged_cons_map {f : ℕ → ℕ} {l : List Chord} {n : ℕ}
    (h : ∀ u ∈ l, f u.2 < 2 * n) : ∀ u ∈ l.map (reChord f), u.2 < 2 * n := fun u hu => by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
  exact h w hw

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- A new chord keeps a state full. -/
theorem isFull_insert {e : 𝟙_ C ⟶ X}
    (he : ∀ {i c}, IsPair c (i, i + 1) →
      (ρ_ X).inv ≫ X ◁ e ≫ d.exch c (i, i + 1) = (λ_ X).inv ≫ e ▷ X)
    {i : ℕ} {q : (d.swapData A).State} (hq : (d.swapData A).IsFull q)
    (hi : i ≤ (d.swapData A).ends q) :
    (d.swapData A).IsFull (d.blockOp (insertRule i e) A q) := by
  obtain ⟨l, x, hv, hr, rfl⟩ := hq
  rw [SwapData.ends_cls] at hi
  refine ⟨_, _, ?_, ?_, (d.insert_cls he i (pre := []) hv).symm⟩
  · simpa [insertRule] using (d.fits_insert (A := A) he i hv.good).valid (pre := []) (post := l)
      (x := x) hv
  · intro u hu
    simp only [List.map_nil, List.nil_append, List.mem_cons, List.length_cons,
      List.length_map] at hu ⊢
    rcases hu with rfl | hu
    · simp only
      omega
    · refine ranged_cons_map (fun w hw => ?_) u hu
      have := hr w hw
      simp only [genShift, Gen.arity, Gen.coarity]
      split_ifs <;> omega

/-- Closing keeps a state full. -/
theorem isFull_remove {i : ℕ} {q : (d.swapData A).State} (hq : (d.swapData A).IsFull q)
    (hi : i + 1 < (d.swapData A).ends q) (hm : (d.swapData A).mate q i = i + 1) :
    (d.swapData A).IsFull (d.blockOp (removeRule i d.close) A q) := by
  obtain ⟨u, l, x, hv, hr, rfl, hu⟩ := hq.front (show i < _ by omega)
  obtain rfl : u = (i, i + 1) := by
    rw [SwapData.mate_cls, mateIn_of_mem hv.good (by simp) hu] at hm
    have := hv.good.lt u (by simp)
    unfold farEnd Has at *
    refine Prod.ext ?_ ?_ <;> split_ifs at hm <;> simp only <;> omega
  rw [SwapData.ends_cls, List.length_cons] at hi
  refine ⟨_, _, ?_, ?_, (d.remove_cls i (pre := []) hv).symm⟩
  · simpa [removeRule] using (d.fits_remove (A := A) i hv.good).valid (pre := []) (post := l)
      (x := x) hv
  · intro u hu
    simp only [List.map_nil, List.nil_append, List.length_map] at hu ⊢
    refine ranged_cons_map (fun w hw => ?_) u hu
    have := hr w (List.mem_cons_of_mem _ hw)
    have := (hv.good.avoid hw)
    simp only [genShift, Gen.arity, Gen.coarity, List.length_cons] at *
    split_ifs <;> omega

/-- Joining keeps a state full. -/
theorem isFull_merge {i : ℕ} {q : (d.swapData A).State} (hq : (d.swapData A).IsFull q)
    (hi : i + 1 < (d.swapData A).ends q) (hm : (d.swapData A).mate q i ≠ i + 1) :
    (d.swapData A).IsFull (d.blockOp (mergeRule i (d.merge i)) A q) := by
  obtain ⟨a, b, l, x, hv, hr, rfl, ha, hb⟩ :=
    hq.front₂ (show i < _ by omega) hi (Nat.ne_of_lt (Nat.lt_succ_self i)) hm
  refine ⟨_, _, ?_, ?_, (d.merge_cls ha hb (pre := []) hv).symm⟩
  · simpa [mergeRule] using (d.fits_merge (A := A) hv.good ha hb).valid (pre := []) (post := l)
      (x := x) hv
  · intro u hu
    simp only [List.map_nil, List.nil_append, List.mem_cons, List.length_cons,
      List.length_map] at hu ⊢
    have hlb := hr b (by simp)
    have hla := hr a (by simp)
    have := hv.good.lt a (by simp)
    have := hv.good.lt b (by simp)
    have hap := (SwapData.good_head hv.good).apart
    simp only [List.length_cons] at hla hlb
    rcases hu with rfl | hu
    · unfold Has ChordApart at *
      simp only [reChord, joinChord, farEnd, genShift, Gen.arity, Gen.coarity]
      split_ifs <;> omega
    · refine ranged_cons_map (fun w hw => ?_) u hu
      have := hr w (by simp [hw])
      have h₁ := ((List.pairwise_cons.1 hv.good.apart).1 w (by simp [hw]))
      have h₂ := ((List.pairwise_cons.1 (SwapData.good_tail hv.good).apart).1 w hw)
      simp only [genShift, Gen.arity, Gen.coarity, List.length_cons] at *
      unfold Has ChordApart at *
      split_ifs <;> omega

/-- Doubling keeps a state full. -/
theorem isFull_double {p : ℕ} {q : (d.swapData A).State} (hq : (d.swapData A).IsFull q)
    (hp : p < (d.swapData A).mate q p) (hm : (d.swapData A).mate q p < (d.swapData A).ends q) :
    (d.swapData A).IsFull (d.blockOp (doubleRule p d.comul) A q) := by
  obtain ⟨u, l, x, hv, hr, rfl, hu⟩ := hq.front (show p < _ by omega)
  obtain ⟨p', r⟩ := u
  have hlt : p' < r := hv.good.lt (p', r) (by simp)
  obtain rfl : p' = p := by
    rw [SwapData.mate_cls, mateIn_of_mem hv.good (by simp) hu] at hp
    unfold farEnd Has at *
    simp only at *
    split_ifs at hp <;> omega
  refine ⟨_, _, ?_, ?_, (d.double_cls (pre := []) hv).symm⟩
  · simpa [doubleRule] using (d.fits_double (A := A) hv.good).valid (pre := []) (post := l)
      (x := x) hv
  · intro u hu
    simp only [List.map_nil, List.nil_append, List.mem_cons, List.length_cons,
      List.length_map] at hu ⊢
    have hh := hr (p', r) (by simp)
    simp only [List.length_cons] at hh
    rcases hu with rfl | rfl | hu
    · simp only; omega
    · simp only; omega
    · refine ranged_cons_map (fun w hw => ?_) u hu
      have := hr w (List.mem_cons_of_mem _ hw)
      simp only [dblShift, List.length_cons] at *
      split_ifs <;> omega

/-- Erasing keeps a state full. -/
theorem isFull_erase {p : ℕ} {q : (d.swapData A).State} (hq : (d.swapData A).IsFull q)
    (hp : p < (d.swapData A).mate q p) (hm : (d.swapData A).mate q p < (d.swapData A).ends q) :
    (d.swapData A).IsFull (d.blockOp (eraseRule p d.counit) A q) := by
  obtain ⟨u, l, x, hv, hr, rfl, hu⟩ := hq.front (show p < _ by omega)
  obtain ⟨p', r⟩ := u
  have hlt : p' < r := hv.good.lt (p', r) (by simp)
  obtain rfl : p' = p := by
    rw [SwapData.mate_cls, mateIn_of_mem hv.good (by simp) hu] at hp
    unfold farEnd Has at *
    simp only at *
    split_ifs at hp <;> omega
  refine ⟨_, _, ?_, ?_, (d.erase_cls (pre := []) hv).symm⟩
  · simpa [eraseRule] using (d.fits_erase (A := A) hv.good).valid (pre := []) (post := l)
      (x := x) hv
  · intro u hu
    simp only [List.map_nil, List.nil_append, List.length_map] at hu ⊢
    have hh := hr (p', r) (by simp)
    refine ranged_cons_map (fun w hw => ?_) u hu
    have := hr w (List.mem_cons_of_mem _ hw)
    have := hv.good.avoid hw
    simp only [eraseShift, List.length_cons] at *
    split_ifs <;> omega

variable (A) in
/-- The states with all positions below their number of ends. -/
abbrev St : Type v :=
  { q : (d.swapData A).State // (d.swapData A).IsFull q }

/-- The operation of a generator on states. -/
def genOp : Gen → ℕ → (d.swapData A).State → (d.swapData A).State
  | .cross o, i, q => (d.swapData A).cross o i q
  | .cup, i, q => d.blockOp (insertRule i d.unit) A q
  | .lam, i, q => d.blockOp (insertRule i d.integral) A q
  | .cap, i, q =>
    if (d.swapData A).mate q i = i + 1 then d.blockOp (removeRule i d.close) A q
    else d.blockOp (mergeRule i (d.merge i)) A q

/-- An operation in range keeps a state full. -/
theorem isFull_genOp {g : Gen} {i : ℕ} {q : (d.swapData A).State}
    (hq : (d.swapData A).IsFull q) (hi : i + g.arity ≤ (d.swapData A).ends q) :
    (d.swapData A).IsFull (d.genOp g i q) := by
  cases g with
  | cross o => exact SwapData.isFull_cross _ hq hi
  | cup => exact d.isFull_insert d.unit_exch hq hi
  | lam => exact d.isFull_insert d.integral_exch hq hi
  | cap =>
    simp only [genOp]
    split
    next h => exact d.isFull_remove hq hi h
    next h => exact d.isFull_merge hq hi h

/-- The operation of a generator on full states, the identity out of range. -/
def act (g : Gen) (i : ℕ) (s : d.St A) : d.St A :=
  if h : i + g.arity ≤ (d.swapData A).ends s.1 then
    ⟨d.genOp g i s.1, d.isFull_genOp s.2 h⟩
  else s

/-- The doubling of the chord with left end `p`, the identity if there is none. -/
def dblAct (p : ℕ) (s : d.St A) : d.St A :=
  if h : p < (d.swapData A).mate s.1 p ∧ (d.swapData A).mate s.1 p < (d.swapData A).ends s.1 then
    ⟨d.blockOp (doubleRule p d.comul) A s.1, d.isFull_double s.2 h.1 h.2⟩
  else s

/-- The erasing of the chord with left end `p`, the identity if there is none. -/
def eraseAct (p : ℕ) (s : d.St A) : d.St A :=
  if h : p < (d.swapData A).mate s.1 p ∧ (d.swapData A).mate s.1 p < (d.swapData A).ends s.1 then
    ⟨d.blockOp (eraseRule p d.counit) A s.1, d.isFull_erase s.2 h.1 h.2⟩
  else s

variable (A) in
/-- The operations on layered states over the source `A`. -/
def layeredOps : LayeredOps.{v} where
  St := d.St A
  size s := (d.swapData A).ends s.1
  mate s := (d.swapData A).mate s.1
  act := d.act
  dbl := d.dblAct
  erase := d.eraseAct

/-- An operation in range. -/
theorem act_val {g : Gen} {i : ℕ} {s : d.St A} (h : i + g.arity ≤ (d.swapData A).ends s.1) :
    (d.act g i s).1 = d.genOp g i s.1 := by
  exact congrArg Subtype.val (dif_pos h)

/-- A doubling of a left end. -/
theorem dblAct_val {p : ℕ} {s : d.St A}
    (h : (d.layeredOps A).IsLeftEnd s p) :
    (d.dblAct p s).1 = d.blockOp (doubleRule p d.comul) A s.1 := by
  exact congrArg Subtype.val (dif_pos h)

/-- An erasing of a left end. -/
theorem eraseAct_val {p : ℕ} {s : d.St A}
    (h : (d.layeredOps A).IsLeftEnd s p) :
    (d.eraseAct p s).1 = d.blockOp (eraseRule p d.counit) A s.1 := by
  exact congrArg Subtype.val (dif_pos h)

end OpsData

end HandleCalculus.FreeBP
