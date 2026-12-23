/-
The operations of layered states on the standard layouts.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Braid
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Ops

/-!
# Standard layouts

The standard layout has the chords of the pairs of ends `2 r`, `2 r + 1`, the leftmost highest.
On it every operation at a pair of ends is a morphism placed at that factor.

## Main definitions

* `HandleCalculus.FreeBP.stdFrom`, `OpsData.stdState`: standard layouts and their states.

## Main results

* `OpsData.insert_std`, `remove_std`, `erase_std`, `merge_std`: the block operations.
* `OpsData.flip_std`, `double_std`, `bundle_std`: the crossings and the doubling.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

/-- The chord of two neighbouring positions. -/
abbrev shortChord (p : ℕ) : Chord := (p, p + 1)

/-- `n` chords of neighbouring positions from `p` on, the leftmost first. -/
def stdFrom : ℕ → ℕ → List Chord
  | _, 0 => []
  | p, n + 1 => shortChord p :: stdFrom (p + 2) n

@[simp] theorem length_stdFrom : ∀ p n : ℕ, (stdFrom p n).length = n
  | _, 0 => rfl
  | p, n + 1 => by simp [stdFrom, length_stdFrom (p + 2) n]

theorem stdFrom_add : ∀ p a b : ℕ, stdFrom p (a + b) = stdFrom p a ++ stdFrom (p + 2 * a) b
  | p, 0, b => by simp [stdFrom]
  | p, a + 1, b => by
    rw [Nat.add_right_comm a 1 b, stdFrom, stdFrom, stdFrom_add (p + 2) a b, List.cons_append,
      show p + 2 + 2 * a = p + 2 * (a + 1) by omega]

theorem mem_stdFrom : ∀ {p n : ℕ} {u : Chord}, u ∈ stdFrom p n →
    p ≤ u.1 ∧ u.2 = u.1 + 1 ∧ u.2 < p + 2 * n
  | _, 0, _, h => absurd h List.not_mem_nil
  | p, n + 1, u, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨le_refl _, rfl, by simp; omega⟩
    · obtain ⟨h₁, h₂, h₃⟩ := mem_stdFrom h
      exact ⟨by omega, h₂, by omega⟩

theorem good_stdFrom : ∀ p n : ℕ, Good (stdFrom p n)
  | _, 0 => ⟨fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil⟩
  | p, n + 1 => by
    refine ⟨fun u hu => by obtain ⟨-, h, -⟩ := mem_stdFrom hu; omega,
      List.pairwise_cons.2 ⟨fun u hu => ?_, (good_stdFrom (p + 2) n).apart⟩⟩
    obtain ⟨h₁, h₂, -⟩ := mem_stdFrom hu
    simp only [ChordApart]
    omega

/-- Renaming the ends of a standard layout that keeps them in place. -/
theorem map_stdFrom_fix {f : ℕ → ℕ} {p n : ℕ} (h : ∀ y, p ≤ y → y < p + 2 * n → f y = y) :
    (stdFrom p n).map (reChord f) = stdFrom p n := by
  refine (List.map_congr_left fun u hu => ?_).trans (List.map_id _)
  obtain ⟨h₁, h₂, h₃⟩ := mem_stdFrom hu
  simp only [reChord, id]
  rw [h u.1 h₁ (by omega), h u.2 (by omega) h₃]

/-- Renaming the ends of a standard layout that moves them all alike. -/
theorem map_stdFrom_move {f : ℕ → ℕ} : ∀ {p q n : ℕ}, (∀ y, p ≤ y → f y + p = y + q) →
    (stdFrom p n).map (reChord f) = stdFrom q n
  | _, _, 0, _ => rfl
  | p, q, n + 1, h => by
    have h₀ := h p le_rfl
    have h₁ := h (p + 1) (by omega)
    rw [stdFrom, stdFrom, List.map_cons,
      map_stdFrom_move (q := q + 2) fun y hy => by have := h y (by omega); omega]
    exact congrArg (· :: _) (Prod.ext (by simp [reChord]; omega) (by simp [reChord]; omega))

/-- A relabelled chord, given by the images of its ends. -/
theorem relabel_eq {i a b a' b' : ℕ}
    (h₁ : (a = i ∧ a' = i + 1) ∨ (a = i + 1 ∧ a' = i) ∨ (a ≠ i ∧ a ≠ i + 1 ∧ a' = a))
    (h₂ : (b = i ∧ b' = i + 1) ∨ (b = i + 1 ∧ b' = i) ∨ (b ≠ i ∧ b ≠ i + 1 ∧ b' = b)) :
    relabel i (a, b) = (a', b') := by
  simp only [relabel, swap_succ_apply]
  refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega

namespace SwapData

variable {E : Type*} (S : SwapData E)

/-- The crossing of two chords of neighbouring heights, the upper strand on the higher chord. -/
theorem cross_middle {o : Bool} {i : ℕ} {pre post : List Chord} {u v : Chord} {x : E}
    (hx : S.Valid (pre ++ u :: v :: post, x)) (hu : Has u (upper o i))
    (hv : Has v (lower o i)) :
    S.cross o i (S.cls (pre ++ u :: v :: post, x)) =
      S.cls (pre ++ relabel i u :: relabel i v :: post, x) := by
  have hg := hx.good
  have hnd := hg.nodup
  have huv : u ≠ v := by
    intro e
    subst e
    simp [List.nodup_append] at hnd
  have hmu : u ∈ pre ++ u :: v :: post := by simp
  have hmv : v ∈ pre ++ u :: v :: post := by simp
  have other : ∀ w ∈ pre ++ u :: v :: post, w ≠ u → w ≠ v → ¬ Has w i ∧ ¬ Has w (i + 1) := by
    intro w hw h₁ h₂
    have e₁ := ((hg.isPair hw hmu h₁).apart).symm.not_has hu
    have e₂ := ((hg.isPair hw hmv h₂).apart).symm.not_has hv
    cases o <;> simp only [upper, lower, if_true, Bool.false_eq_true, if_false] at e₁ e₂ <;>
      exact ⟨by assumption, by assumption⟩
  have hn : (i, i + 1) ∉ pre ++ u :: v :: post := by
    intro h
    have e₁ := hg.eq_of_has h hmu (show Has ((i, i + 1) : Chord) (upper o i) by
      cases o <;> simp [Has, upper]) hu
    have e₂ := hg.eq_of_has h hmv (show Has ((i, i + 1) : Chord) (lower o i) by
      cases o <;> simp [Has, lower]) hv
    exact huv (e₁.symm.trans e₂)
  have hok : UpperFirst o i (pre ++ u :: v :: post) := by
    simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
    obtain ⟨-, ⟨hu', hv', -⟩, hd⟩ := hnd
    simp only [UpperFirst, List.pairwise_append, List.pairwise_cons, List.mem_cons]
    have key : ∀ a b, a ∈ pre ++ u :: v :: post → b ∈ pre ++ u :: v :: post →
        Has a (lower o i) ∧ Has b (upper o i) → a = v ∧ b = u := fun a b ha hb e =>
      ⟨hg.eq_of_has ha hmv e.1 hv, hg.eq_of_has hb hmu e.2 hu⟩
    refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_⟩
    · refine List.pairwise_of_forall_mem_list fun a ha b hb e => ?_
      exact hd a ha _ (Or.inr (Or.inl rfl)) (key a b (by simp [ha]) (by simp [hb]) e).1
    · intro b hb e
      have := (key u b hmu (by rcases hb with rfl | hb <;> simp [*]) e).1
      exact huv this
    · intro b hb e
      have := (key v b hmv (by simp [hb]) e).2
      subst this
      exact hu' (Or.inr hb)
    · refine List.pairwise_of_forall_mem_list fun a ha b hb e => ?_
      have := (key a b (by simp [ha]) (by simp [hb]) e).1
      subst this
      exact hv' ha
    · intro a ha b hb e
      exact hd a ha _ (Or.inr (Or.inl rfl)) (key a b (by simp [ha]) (by
        rcases hb with rfl | rfl | hb <;> simp [*]) e).1
  rw [S.cross_cls hx hok]
  simp only [crossRaw, if_neg hn, List.map_append, List.map_cons]
  have fix : ∀ w ∈ pre ++ u :: v :: post, w ≠ u → w ≠ v → relabel i w = w := by
    intro w hw h₁ h₂
    obtain ⟨e₁, e₂⟩ := other w hw h₁ h₂
    unfold Has at e₁ e₂
    push Not at e₁ e₂
    simp only [relabel, swap_succ_apply]
    refine Prod.ext ?_ ?_ <;> simp [e₁.1, e₁.2, e₂.1, e₂.2]
  simp only [List.nodup_append, List.nodup_cons, List.mem_cons] at hnd
  obtain ⟨-, ⟨hu', hv', -⟩, hd⟩ := hnd
  congr 2
  congr 1
  · exact (List.map_congr_left fun w hw => fix w (by simp [hw])
      (hd w hw u (Or.inl rfl)) (hd w hw v (Or.inr (Or.inl rfl)))).trans (List.map_id' _)
  · refine congrArg (relabel i u :: ·) (congrArg (relabel i v :: ·) ?_)
    exact (List.map_congr_left fun w hw => fix w (by simp [hw])
      (fun e => hu' (Or.inr (e ▸ hw))) (fun e => hv' (e ▸ hw))).trans (List.map_id' _)

end SwapData

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X A : C}

namespace OpsData

variable (d : OpsData X)

/-- The state of a standard layout with its element. -/
def stdState (x : Elem A X) : (d.swapData A).State :=
  (d.swapData A).cls (stdFrom 0 x.1, x)

/-- A standard layout is valid. -/
theorem valid_std (x : Elem A X) : (d.swapData A).Valid (stdFrom 0 x.1, x) :=
  ⟨good_stdFrom 0 x.1, (length_stdFrom 0 x.1).symm⟩

/-- The split of a standard layout at a block of `a` chords. -/
theorem valid_std_split {x : Elem A X} {r a m : ℕ} (h : x.1 = r + (a + m)) :
    (d.swapData A).Valid
      (stdFrom 0 r ++ (stdFrom (2 * r) a ++ stdFrom (2 * r + 2 * a) m), x) := by
  have := d.valid_std x
  rwa [h, stdFrom_add, Nat.zero_add, stdFrom_add] at this

theorem stdState_split {x : Elem A X} {r a m : ℕ} (h : x.1 = r + (a + m)) :
    d.stdState x = (d.swapData A).cls
      (stdFrom 0 r ++ (stdFrom (2 * r) a ++ stdFrom (2 * r + 2 * a) m), x) := by
  rw [stdState, h, stdFrom_add, Nat.zero_add, stdFrom_add]

/-- A chord inserted at a pair of ends of a standard layout. -/
theorem insert_std {e : 𝟙_ C ⟶ X}
    (he : ∀ {i c}, IsPair c (i, i + 1) →
      (ρ_ X).inv ≫ X ◁ e ≫ d.exch c (i, i + 1) = (λ_ X).inv ≫ e ▷ X)
    (x : Elem A X) {r : ℕ} (h : r ≤ x.1) :
    d.blockOp (insertRule (2 * r) e) A (d.stdState x) = d.stdState (place r (insertMap e) x) := by
  obtain ⟨m, hm⟩ : ∃ m, x.1 = r + (0 + m) := ⟨x.1 - r, by omega⟩
  have hp := place_fst (k := r) (insertMap e) (x := x) (by omega)
  rw [d.stdState_split hm, d.stdState_split (show (place r (insertMap e) x).1 = r + (1 + m) by omega)]
  have := d.insert_cls he (2 * r) (d.valid_std_split hm)
  simp only [stdFrom, List.nil_append, Nat.mul_zero, Nat.add_zero, length_stdFrom] at this ⊢
  rw [this, map_stdFrom_fix fun y _ hy => by simp [genShift]; omega,
    map_stdFrom_move (q := 2 * r + 2 * 1) fun y hy => by
      simp only [genShift, Gen.coarity, Gen.arity]
      split_ifs <;> omega]
  rfl

/-- A chord of a standard layout closed. -/
theorem remove_std (x : Elem A X) {r : ℕ} (h : r + 1 ≤ x.1) :
    d.blockOp (removeRule (2 * r) d.close) A (d.stdState x) =
      d.stdState (place r (removeMap d.close) x) := by
  obtain ⟨m, hm⟩ : ∃ m, x.1 = r + (1 + m) := ⟨x.1 - r - 1, by omega⟩
  have hp := place_fst (k := r) (removeMap d.close) (x := x) h
  rw [d.stdState_split hm,
    d.stdState_split (show (place r (removeMap d.close) x).1 = r + (0 + m) by omega)]
  have := d.remove_cls (2 * r) (pre := stdFrom 0 r) (post := stdFrom (2 * r + 2) m) (x := x)
    (d.valid_std_split hm)
  simp only [stdFrom, List.nil_append, List.cons_append, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
    length_stdFrom] at this ⊢
  rw [this, map_stdFrom_fix fun y _ hy => by simp [genShift]; omega,
    map_stdFrom_move (q := 2 * r) fun y hy => by
      simp only [genShift, Gen.coarity, Gen.arity]
      split_ifs <;> omega]

/-- A chord of a standard layout erased. -/
theorem erase_std (x : Elem A X) {r : ℕ} (h : r + 1 ≤ x.1) :
    d.blockOp (eraseRule (2 * r) d.counit) A (d.stdState x) =
      d.stdState (place r (removeMap d.counit) x) := by
  obtain ⟨m, hm⟩ : ∃ m, x.1 = r + (1 + m) := ⟨x.1 - r - 1, by omega⟩
  have hp := place_fst (k := r) (removeMap d.counit) (x := x) h
  rw [d.stdState_split hm,
    d.stdState_split (show (place r (removeMap d.counit) x).1 = r + (0 + m) by omega)]
  have := d.erase_cls (p := 2 * r) (q := 2 * r + 1) (pre := stdFrom 0 r)
    (post := stdFrom (2 * r + 2) m) (x := x) (d.valid_std_split hm)
  simp only [stdFrom, List.nil_append, List.cons_append, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
    length_stdFrom] at this ⊢
  rw [this, map_stdFrom_fix fun y _ hy => by simp [eraseShift]; omega,
    map_stdFrom_move (q := 2 * r) fun y hy => by
      simp only [eraseShift]
      split_ifs <;> omega]

/-- Two neighbouring chords of a standard layout joined. -/
theorem merge_std (x : Elem A X) {r : ℕ} (h : r + 2 ≤ x.1) :
    d.blockOp (mergeRule (2 * r + 1) (d.merge (2 * r + 1))) A (d.stdState x) =
      d.stdState (place r (joinMap (d.merge 1 (0, 1) (2, 3))) x) := by
  obtain ⟨m, hm⟩ : ∃ m, x.1 = r + (2 + m) := ⟨x.1 - r - 2, by omega⟩
  have hp := place_fst (k := r) (joinMap (d.merge 1 (0, 1) (2, 3))) (x := x) h
  have hc : d.merge (2 * r + 1) (2 * r, 2 * r + 1) (2 * r + 2, 2 * r + 2 + 1) =
      d.merge 1 (0, 1) (2, 3) := by
    refine d.merge_congr ⟨by simp, by simp, ?_⟩ ⟨by simp, by simp, ?_⟩ (Or.inr rfl) (Or.inl rfl)
      (Or.inr rfl) (Or.inl rfl) ?_ ?_ ?_ <;> simp [ChordApart, SameConfig] <;> omega
  rw [d.stdState_split hm, d.stdState_split (show
    (place r (joinMap (d.merge 1 (0, 1) (2, 3))) x).1 = r + (1 + m) by omega)]
  have := d.merge_cls (i := 2 * r + 1) (a := (2 * r, 2 * r + 1))
    (b := (2 * r + 2, 2 * r + 2 + 1)) (Or.inr rfl) (Or.inl rfl) (pre := stdFrom 0 r)
    (post := stdFrom (2 * r + 4) m) (x := x) (d.valid_std_split hm)
  simp only [stdFrom, List.nil_append, List.cons_append, Nat.mul_one, shortChord,
    length_stdFrom] at this ⊢
  rw [show 2 * r + 2 * 2 = 2 * r + 4 by omega, this, hc,
    map_stdFrom_fix fun y _ hy => by simp [genShift]; omega,
    map_stdFrom_move (q := 2 * r + 2) fun y hy => by
      simp only [genShift, Gen.coarity, Gen.arity]
      split_ifs <;> omega]
  congr 1
  refine Prod.ext (congrArg (_ ++ ·) (congrArg (· :: _) ?_)) rfl
  have ea : farEnd (2 * r, 2 * r + 1) (2 * r + 1) = 2 * r := by simp [farEnd]
  have eb : farEnd (2 * r + 2, 2 * r + 2 + 1) (2 * r + 1 + 1) = 2 * r + 2 + 1 := by simp [farEnd]
  simp only [joinChord, ea, eb, reChord, genShift, Gen.coarity, Gen.arity,
    min_eq_left (show 2 * r ≤ 2 * r + 2 + 1 by omega),
    max_eq_right (show 2 * r ≤ 2 * r + 2 + 1 by omega)]
  refine Prod.ext ?_ ?_ <;> simp only <;> split_ifs <;> omega

/-- The crossing of the two ends of a chord of a standard layout. -/
theorem flip_std (o : Bool) (x : Elem A X) {r : ℕ} (h : r + 1 ≤ x.1) :
    (d.swapData A).cross o (2 * r) (d.stdState x) =
      d.stdState (place r (oneMap (d.flipMap o)) x) := by
  obtain ⟨m, hm⟩ : ∃ m, x.1 = r + (1 + m) := ⟨x.1 - r - 1, by omega⟩
  have hp := place_fst (k := r) (oneMap (d.flipMap o)) (x := x) h
  have hv := d.valid_std_split hm
  rw [d.stdState_split hm,
    d.stdState_split (show (place r (oneMap (d.flipMap o)) x).1 = r + (1 + m) by omega)]
  simp only [stdFrom, List.nil_append, List.cons_append, Nat.mul_one, shortChord] at hv ⊢
  have hmem : ((2 * r, 2 * r + 1) : Chord) ∈
      stdFrom 0 r ++ (2 * r, 2 * r + 1) :: stdFrom (2 * r + 2) m := by simp
  rw [(d.swapData A).cross_cls hv ?_]
  · simp only [SwapData.crossRaw, if_pos hmem]
    rw [idxOf_middle _ fun hh => ?_, length_stdFrom]
    · rfl
    · obtain ⟨-, -, h₃⟩ := mem_stdFrom hh
      simp only at h₃
      omega
  · refine above_of_mem hv.good hmem ?_ ?_ <;> cases o <;> simp [Has, upper, lower]

/-- A chord of a standard layout doubled and the copies separated by two crossings. -/
theorem double_std (x : Elem A X) {r : ℕ} (h : r + 1 ≤ x.1) :
    (d.swapData A).cross true (2 * r + 1) ((d.swapData A).cross true (2 * r + 2)
        (d.blockOp (doubleRule (2 * r) d.comul) A (d.stdState x))) =
      d.stdState (place r
        (splitMap (d.comul ≫ d.exch (0, 3) (1, 2) ≫ d.exch (2, 3) (0, 1))) x) := by
  obtain ⟨m, hm⟩ : ∃ m, x.1 = r + (1 + m) := ⟨x.1 - r - 1, by omega⟩
  set S := d.swapData A
  have hp := place_fst (k := r)
    (splitMap (d.comul ≫ d.exch (0, 3) (1, 2) ≫ d.exch (2, 3) (0, 1))) (x := x) h
  rw [d.stdState_split hm, d.stdState_split (show
    (place r (splitMap (d.comul ≫ d.exch (0, 3) (1, 2) ≫ d.exch (2, 3) (0, 1))) x).1 =
      r + (2 + m) by omega)]
  have hv := d.valid_std_split hm
  simp only [stdFrom, List.nil_append, List.cons_append, Nat.mul_one, shortChord] at hv ⊢
  rw [d.double_cls hv, map_stdFrom_fix fun y _ hy => by simp [dblShift]; omega,
    map_stdFrom_move (q := 2 * r + 4) fun y hy => by
      simp only [dblShift]
      split_ifs <;> omega,
    show 2 * r + 2 * 2 = 2 * r + 4 by omega, length_stdFrom]
  have hy := place_fst (k := r) (splitMap d.comul) (x := x) h
  generalize hy' : place r (splitMap d.comul) x = y at hy ⊢
  have g₁ : Good (stdFrom 0 r ++
      (2 * r, 2 * r + 1 + 2) :: (2 * r + 1, 2 * r + 1 + 1) :: stdFrom (2 * r + 4) m) := by
    refine ⟨fun u hu => ?_, ?_⟩
    · rcases List.mem_append.1 hu with hu | hu
      · exact (good_stdFrom 0 r).lt u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · simp only; omega
      · simp only; omega
      · exact (good_stdFrom _ m).lt u hu
    · refine List.pairwise_append.2 ⟨(good_stdFrom 0 r).apart, List.pairwise_cons.2
        ⟨fun u hu => ?_, List.pairwise_cons.2 ⟨fun u hu => ?_, (good_stdFrom _ m).apart⟩⟩,
        fun u hu w hw => ?_⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · simp only [ChordApart]; omega
        · obtain ⟨h₁, h₂, -⟩ := mem_stdFrom hu
          simp only [ChordApart]; omega
      · obtain ⟨h₁, h₂, -⟩ := mem_stdFrom hu
        simp only [ChordApart]; omega
      · obtain ⟨-, h₂, h₃⟩ := mem_stdFrom hu
        simp only [List.mem_cons] at hw
        rcases hw with rfl | rfl | hw
        · simp only [ChordApart]; omega
        · simp only [ChordApart]; omega
        · obtain ⟨k₁, k₂, -⟩ := mem_stdFrom hw
          simp only [ChordApart]; omega
  have v₁ : S.Valid (stdFrom 0 r ++
      (2 * r, 2 * r + 1 + 2) :: (2 * r + 1, 2 * r + 1 + 1) :: stdFrom (2 * r + 4) m, y) :=
    ⟨g₁, show y.1 = _ by simp; omega⟩
  rw [S.cls_exchange v₁]
  have v₂ := v₁.exchange
  rw [length_stdFrom] at v₂ ⊢
  rw [S.cross_middle v₂ (by simp [Has, upper]) (by simp [Has, lower])]
  have r₁ : relabel (2 * r + 2) (2 * r + 1, 2 * r + 1 + 1) = (2 * r + 1, 2 * r + 3) :=
    relabel_eq (by omega) (by omega)
  have r₂ : relabel (2 * r + 2) (2 * r, 2 * r + 1 + 2) = (2 * r, 2 * r + 2) :=
    relabel_eq (by omega) (by omega)
  rw [r₁, r₂]
  have v₃ : S.Valid (stdFrom 0 r ++ (2 * r + 1, 2 * r + 3) :: (2 * r, 2 * r + 2) ::
      stdFrom (2 * r + 4) m, S.swap (2 * r, 2 * r + 1 + 2) (2 * r + 1, 2 * r + 1 + 1) r y) := by
    refine ⟨⟨fun u hu => ?_, ?_⟩, (S.len_swap _ _ _ _).trans (show y.1 = _ by simp; omega)⟩
    · rcases List.mem_append.1 hu with hu | hu
      · exact (good_stdFrom 0 r).lt u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | rfl | hu
      · simp only; omega
      · simp only; omega
      · exact (good_stdFrom _ m).lt u hu
    · refine List.pairwise_append.2 ⟨(good_stdFrom 0 r).apart, List.pairwise_cons.2
        ⟨fun u hu => ?_, List.pairwise_cons.2 ⟨fun u hu => ?_, (good_stdFrom _ m).apart⟩⟩,
        fun u hu w hw => ?_⟩
      · rcases List.mem_cons.1 hu with rfl | hu
        · simp only [ChordApart]; omega
        · obtain ⟨h₁, h₂, -⟩ := mem_stdFrom hu
          simp only [ChordApart]; omega
      · obtain ⟨h₁, h₂, -⟩ := mem_stdFrom hu
        simp only [ChordApart]; omega
      · obtain ⟨-, h₂, h₃⟩ := mem_stdFrom hu
        simp only [List.mem_cons] at hw
        rcases hw with rfl | rfl | hw
        · simp only [ChordApart]; omega
        · simp only [ChordApart]; omega
        · obtain ⟨k₁, k₂, -⟩ := mem_stdFrom hw
          simp only [ChordApart]; omega
  rw [S.cross_middle v₃ (by simp [Has, upper]) (by simp [Has, lower])]
  have r₃ : relabel (2 * r + 1) (2 * r + 1, 2 * r + 3) = (2 * r + 2, 2 * r + 2 + 1) :=
    relabel_eq (by omega) (by omega)
  have r₄ : relabel (2 * r + 1) (2 * r, 2 * r + 2) = (2 * r, 2 * r + 1) :=
    relabel_eq (by omega) (by omega)
  rw [r₃, r₄]
  have v₄ : S.Valid (stdFrom 0 r ++ (2 * r + 2, 2 * r + 2 + 1) :: (2 * r, 2 * r + 1) ::
      stdFrom (2 * r + 4) m, S.swap (2 * r, 2 * r + 1 + 2) (2 * r + 1, 2 * r + 1 + 1) r y) := by
    refine ⟨(good_stdFrom 0 (r + (2 + m))).of_perm ?_,
      (S.len_swap _ _ _ _).trans (show y.1 = _ by simp; omega)⟩
    rw [stdFrom_add, stdFrom_add, Nat.zero_add]
    exact (List.Perm.swap _ _ _).append_left _
  rw [S.cls_exchange v₄, length_stdFrom]
  congr 1
  refine Prod.ext rfl ?_
  change place r (twoMap (d.exch _ _)) (place r (twoMap (d.exch _ _)) y) = _
  have e₁ : d.exch (2 * r, 2 * r + 1 + 2) (2 * r + 1, 2 * r + 1 + 1) = d.exch (0, 3) (1, 2) := by
    refine d.exch_congr ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_ <;>
      simp [ChordApart, SameConfig] <;> omega
  have e₂ : d.exch (2 * r + 2, 2 * r + 2 + 1) (2 * r, 2 * r + 1) = d.exch (2, 3) (0, 1) := by
    refine d.exch_congr ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_ <;>
      simp [ChordApart, SameConfig] <;> omega
  rw [e₁, e₂, place_place _ _ (show r + 2 ≤ y.1 by omega), ← hy', place_place _ _ h, twoMap_comp]
  refine congrArg (fun g => place r g x) ?_
  simp [splitMap, twoMap]

/-- The crossing of two pairs of ends of a standard layout. -/
theorem bundle_std (x : Elem A X) {r : ℕ} (h : r + 2 ≤ x.1) :
    (d.swapData A).cross true (2 * r + 1) ((d.swapData A).cross true (2 * r)
        ((d.swapData A).cross true (2 * r + 2) ((d.swapData A).cross true (2 * r + 1)
          (d.stdState x)))) =
      d.stdState (place r (twoMap (d.exch (2, 3) (0, 1))) x) := by
  obtain ⟨m, hm⟩ : ∃ m, x.1 = r + (2 + m) := ⟨x.1 - r - 2, by omega⟩
  set S := d.swapData A
  have hv := d.valid_std_split hm
  simp only [stdFrom, List.nil_append, List.cons_append, shortChord,
    show 2 * r + 2 * 2 = 2 * r + 4 by omega] at hv
  have hp := place_fst (k := r) (twoMap (d.exch (2, 3) (0, 1))) (x := x) h
  rw [d.stdState_split hm, d.stdState_split (show
    (place r (twoMap (d.exch (2, 3) (0, 1))) x).1 = r + (2 + m) by omega)]
  simp only [stdFrom, List.nil_append, List.cons_append, shortChord,
    show 2 * r + 2 * 2 = 2 * r + 4 by omega]
  have step : ∀ {i : ℕ} {u v u' v' : Chord},
      S.Valid (stdFrom 0 r ++ u :: v :: stdFrom (2 * r + 4) m, x) → Has u i → Has v (i + 1) →
      relabel i u = u' → relabel i v = v' → 2 * r ≤ u'.1 ∧ u'.1 < u'.2 ∧ u'.2 < 2 * r + 4 →
      2 * r ≤ v'.1 ∧ v'.1 < v'.2 ∧ v'.2 < 2 * r + 4 → ChordApart u' v' →
      S.cross true i (S.cls (stdFrom 0 r ++ u :: v :: stdFrom (2 * r + 4) m, x)) =
          S.cls (stdFrom 0 r ++ u' :: v' :: stdFrom (2 * r + 4) m, x) ∧
        S.Valid (stdFrom 0 r ++ u' :: v' :: stdFrom (2 * r + 4) m, x) := by
    intro i u v u' v' hx hu hw eu ev bu bv hap
    refine ⟨eu ▸ ev ▸ S.cross_middle hx hu hw, ⟨fun w hw' => ?_, ?_⟩,
      hx.len.trans (by simp)⟩
    · rcases List.mem_append.1 hw' with hw' | hw'
      · exact (good_stdFrom 0 r).lt w hw'
      simp only [List.mem_cons] at hw'
      rcases hw' with rfl | rfl | hw'
      · exact bu.2.1
      · exact bv.2.1
      · exact (good_stdFrom _ m).lt w hw'
    · refine List.pairwise_append.2 ⟨(good_stdFrom 0 r).apart, List.pairwise_cons.2
        ⟨fun w hw' => ?_, List.pairwise_cons.2 ⟨fun w hw' => ?_, (good_stdFrom _ m).apart⟩⟩,
        fun a ha w hw' => ?_⟩
      · rcases List.mem_cons.1 hw' with rfl | hw'
        · exact hap
        · obtain ⟨h₁, h₂, -⟩ := mem_stdFrom hw'
          simp only [ChordApart]; omega
      · obtain ⟨h₁, h₂, -⟩ := mem_stdFrom hw'
        simp only [ChordApart]; omega
      · obtain ⟨-, h₂, h₃⟩ := mem_stdFrom ha
        simp only [List.mem_cons] at hw'
        rcases hw' with rfl | rfl | hw'
        · simp only [ChordApart]; omega
        · simp only [ChordApart]; omega
        · obtain ⟨k₁, k₂, -⟩ := mem_stdFrom hw'
          simp only [ChordApart]; omega
  obtain ⟨c₁, v₁⟩ := step (i := 2 * r + 1) (u' := (2 * r, 2 * r + 2))
    (v' := (2 * r + 1, 2 * r + 3)) hv (by simp [Has]) (by simp [Has])
    (relabel_eq (by omega) (by omega)) (relabel_eq (by omega) (by omega))
    (by simp only; omega) (by simp only; omega) (by simp only [ChordApart]; omega)
  obtain ⟨c₂, v₂⟩ := step (i := 2 * r + 2) (u' := (2 * r, 2 * r + 3))
    (v' := (2 * r + 1, 2 * r + 2)) v₁ (by simp [Has]) (by simp [Has])
    (relabel_eq (by omega) (by omega)) (relabel_eq (by omega) (by omega))
    (by simp only; omega) (by simp only; omega) (by simp only [ChordApart]; omega)
  obtain ⟨c₃, v₃⟩ := step (i := 2 * r) (u' := (2 * r + 1, 2 * r + 3))
    (v' := (2 * r, 2 * r + 2)) v₂ (by simp [Has]) (by simp [Has])
    (relabel_eq (by omega) (by omega)) (relabel_eq (by omega) (by omega))
    (by simp only; omega) (by simp only; omega) (by simp only [ChordApart]; omega)
  obtain ⟨c₄, v₄⟩ := step (i := 2 * r + 1) (u' := (2 * r + 2, 2 * r + 2 + 1))
    (v' := (2 * r, 2 * r + 1)) v₃ (by simp [Has]) (by simp [Has])
    (relabel_eq (by omega) (by omega)) (relabel_eq (by omega) (by omega))
    (by simp only; omega) (by simp only; omega) (by simp only [ChordApart]; omega)
  rw [c₁, c₂, c₃, c₄, S.cls_exchange v₄, length_stdFrom]
  congr 1
  refine Prod.ext rfl ?_
  change place r (twoMap (d.exch _ _)) x = _
  have e₂ : d.exch (2 * r + 2, 2 * r + 2 + 1) (2 * r, 2 * r + 1) = d.exch (2, 3) (0, 1) := by
    refine d.exch_congr ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ ?_ <;>
      simp [ChordApart, SameConfig] <;> omega
  rw [e₂]

end OpsData

end HandleCalculus.FreeBP
