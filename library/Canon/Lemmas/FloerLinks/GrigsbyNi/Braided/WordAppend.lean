/-
Letters between the open positions, added at the end of a word, keep the top dimension.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braided.Picture
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.CodeReverse
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.Lanes

/-!
# Words with letters added between the open positions

If a word gets at its end letters between the first `n` positions only, the strands pass them
just before their meetings with the ray and keep their positions in between.  Read backwards
these are crossings in lanes after the meetings, so the top dimension stays.

## Main results

* `FloerLinks.GrigsbyNi.Braided.exists_isWordCode_bounded`: bounded weights of codes of words.
* `FloerLinks.GrigsbyNi.Braided.exists_isWordCode_append`: the same top dimension.
-/

open Grid.BraidGrid Relation Set Function Diagram KhovanovB
open scoped Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Braided

open Seam Seam.StrandCode Braid Braid.ClosedBraid FloerLinks.GrigsbyNi
  FloerLinks.GrigsbyNi.Braiding

variable {m n : ℕ} {w v : List (Fin (m - 1) × Bool)} {hn : n ≤ m}

variable (w) in
/-- Every strand of the closed word passes a position below `n`. -/
def HasMeetings (n : ℕ) : Prop :=
  ∀ k : Fin m, ∃ k' : Fin m, (k' : ℕ) < n ∧ (strandPerm w).SameCycle k k'

/-- **A word has a code with bounded weights.** -/
theorem exists_isWordCode_bounded (hn : n ≤ m) (hw : HasMeetings w n) :
    ∃ S, IsWordCode w hn S ∧ S.IsBounded := by
  set C := closedBraid w (cycleMin (strandPerm w))
    (existsUnique_sameCycle_cycleMin (strandPerm w))
  have hC := isClosedBraidFrom_closedBraid w (cycleMin (strandPerm w))
    (existsUnique_sameCycle_cycleMin (strandPerm w))
  obtain ⟨K, hK, -⟩ := exists_push (a := puncture m n) (ε := 0) C fun i t => by
    rw [notMem_obstacle_zero]
    simpa [lineDist, vertProj, Real.sqrt_pos] using lineDist_pos (shadow_ne_puncture hC hn i t)
  obtain ⟨S, hS, hbd, -⟩ := exists_presents_wordCode hn hC (fun i => hw _) hK
  exact ⟨S, hS, hbd⟩

/-- Letters between positions below `n` leave the others alone. -/
theorem strandPerm_apply_of_le (hv : ∀ a ∈ v, a.1.val + 1 < n) {k : Fin m} (hk : n ≤ k) :
    strandPerm v k = k := by
  have h := strandPerm_take_eq_of_not_mem v k (j := 0) (Nat.zero_le v.length) le_rfl fun c _ _ => by
    have := hv _ (List.get_mem v c)
    simp only [List.take_zero, strandPerm_nil, Equiv.Perm.one_apply]
    omega
  simpa [strandPerm_nil] using h

/-- **Added letters between positions below `n` keep the meetings.** -/
theorem HasMeetings.append (hw : HasMeetings w n) (hv : ∀ a ∈ v, a.1.val + 1 < n) :
    HasMeetings (w ++ v) n := by
  intro k
  by_contra hno
  push Not at hno
  have hge : ∀ j : ℕ, n ≤ (((strandPerm (w ++ v)) ^ j) k : ℕ) := fun j => not_lt.1 fun h =>
    hno _ h ⟨(j : ℤ), by rw [zpow_natCast]⟩
  have heq : ∀ j : ℕ, (strandPerm w ^ j) k = ((strandPerm (w ++ v)) ^ j) k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 := hge (j + 1)
      rw [pow_succ', Equiv.Perm.mul_apply] at h1
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
      rw [strandPerm_append, Equiv.Perm.mul_apply] at h1 ⊢
      exact ((strandPerm v).injective (strandPerm_apply_of_le hv h1)).symm.trans rfl
  obtain ⟨k', hk', hcyc⟩ := hw k
  obtain ⟨j, -, hj⟩ := hcyc.exists_pow_eq'
  exact absurd (hge j) (not_le.2 (by rw [← heq, hj]; exact hk'))

/-- A node with the crossings renumbered. -/
def castNode {a b : ℕ} (h : a = b) : Node n a ≃ Node n b :=
  Equiv.sumCongr (Equiv.refl _) ((finCongr h).prodCongr (Equiv.refl _))

/-- A code with the crossings renumbered. -/
def castCode {a b : ℕ} (h : a = b) (S : StrandCode n a) : StrandCode n b where
  succ := (castNode h).permCongr S.succ
  oriented := fun c => S.oriented (finCongr h.symm c)

/-- Renumbering without change. -/
theorem castCode_refl {a : ℕ} (S : StrandCode n a) : castCode rfl S = S := by
  have hN : castNode (n := n) (rfl : a = a) = Equiv.refl _ := Equiv.ext fun z => by
    rcases z with j | ⟨c, b⟩ <;> rfl
  cases S
  simp only [castCode, hN, StrandCode.mk.injEq]
  exact ⟨Equiv.ext fun z => rfl, funext fun c => rfl⟩

/-- Renumbering keeps the top dimension. -/
theorem topDim_castCode {a b : ℕ} (h : a = b) (S : StrandCode n a) (K : Type*) [Field K] :
    (castCode h S).topDim K = S.topDim K := by
  subst h; rw [castCode_refl]

/-- Renumbering keeps the bound on weights. -/
theorem isBounded_castCode {a b : ℕ} (h : a = b) {S : StrandCode n a} (hS : S.IsBounded) :
    (castCode h S).IsBounded := by
  subst h; rwa [castCode_refl]

variable (w v) in
/-- An old letter among those of the longer word. -/
def oldLetter (c : Fin w.length) : Fin (w ++ v).length :=
  finCongr (List.length_append (as := w) (bs := v)).symm (Fin.castAdd v.length c)

variable (w v) in
/-- An added letter among those of the longer word. -/
def newLetter (e : Fin v.length) : Fin (w ++ v).length :=
  finCongr (List.length_append (as := w) (bs := v)).symm (Fin.natAdd w.length e)

/-- An old letter is the letter of the word. -/
theorem entry_oldLetter (c : Fin w.length) (b : Bool) :
    entry (w ++ v) (oldLetter w v c) b = entry w c b := by
  have hg : (w ++ v).get (oldLetter w v c) = w.get c := by
    simp [oldLetter, List.getElem_append_left]
  simp only [entry, side, lo, hi, sgn, Grid.BraidGrid.pos, hg]
  rfl

/-- The signs of old letters. -/
theorem sgn_oldLetter (c : Fin w.length) : sgn (w ++ v) (oldLetter w v c) = sgn w c := by
  simp [sgn, oldLetter, List.getElem_append_left]

/-- An added letter is between positions below `n`. -/
theorem entry_newLetter_lt (hv : ∀ a ∈ v, a.1.val + 1 < n) (e : Fin v.length) (b : Bool) :
    (entry (w ++ v) (newLetter w v e) b : ℕ) < n := by
  have hg : (w ++ v).get (newLetter w v e) = v.get e := by
    simp [newLetter, List.getElem_append_right]
  have := hv _ (List.get_mem v e)
  rcases entry_eq (newLetter w v e) b with h | h <;> rw [h] <;>
    simp only [lo, hi, Grid.BraidGrid.pos, hg] <;> omega

/-- A point of the longer word on the shorter one: the added levels shrink to the last. -/
def squeeze (x : Point (w ++ v)) : Point w :=
  (⟨min x.1.val w.length, Nat.lt_succ_of_le (min_le_right _ _)⟩, x.2)

/-- Steps shrink to steps. -/
theorem steps_squeeze {x y : Point (w ++ v)} (h : Steps (w ++ v) n x y) :
    Steps w n (squeeze x) (squeeze y) := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih =>
    refine ih.trans ?_
    cases hs with
    | closing k hk =>
      refine .single ?_
      have := Step.closing (w := w) k hk
      simpa [squeeze, List.length_append, Fin.ext_iff, Fin.last] using this
    | vertical t k hlo hhi =>
      by_cases ht : t.val < w.length
      · refine .single ?_
        have hne : k ≠ lo w ⟨t, ht⟩ ∧ k ≠ hi w ⟨t, ht⟩ := by
          refine ⟨fun e => hlo ?_, fun e => hhi ?_⟩ <;>
          · rw [e]
            simp [lo, hi, Grid.BraidGrid.pos, List.getElem_append_left ht]
        have := Step.vertical (n := n) (⟨t, ht⟩ : Fin w.length) k hne.1 hne.2
        simp only [squeeze, Fin.val_castSucc, Fin.val_succ]
        convert this using 2 <;> simp <;> omega
      · rw [show squeeze (t.castSucc, k) = squeeze (t.succ, k) from
          Prod.ext (Fin.ext (by simp only [squeeze, Fin.val_castSucc, Fin.val_succ]; omega)) rfl]

/-- A position below `n` stays, upwards. -/
theorem steps_below {u : List (Fin (m - 1) × Bool)} {x y : Point u} (h : Steps u n x y)
    (hx : (x.2 : ℕ) < n) : y.2 = x.2 ∧ x.1.val ≤ y.1.val := by
  induction h with
  | refl => exact ⟨rfl, le_rfl⟩
  | tail _ hs ih =>
    cases hs with
    | vertical t k => exact ⟨ih.1, ih.2.trans (by simp)⟩
    | closing k hk =>
      have := congrArg Fin.val ih.1
      simp only at this
      omega

/-- **Letters between the first `n` positions, added at the end, keep the top dimension.** -/
theorem exists_isWordCode_append {S : StrandCode n w.length} (hS : IsWordCode w hn S)
    (hw : HasMeetings w n) (hv : ∀ a ∈ v, a.1.val + 1 < n) :
    ∃ S', IsWordCode (w ++ v) hn S' ∧ S'.IsBounded ∧
      ∀ (K : Type) [Field K], S'.topDim K = S.topDim K := by
  obtain ⟨S', hS', hbd⟩ := exists_isWordCode_bounded hn (hw.append hv)
  refine ⟨S', hS', hbd, fun K _ => ?_⟩
  have hlen : (w ++ v).length = w.length + v.length := List.length_append
  set S'' := castCode hlen S' with hS''
  let lane : Fin v.length × Bool → Fin n := fun q =>
    ⟨n - 1 - (entry (w ++ v) (newLetter w v q.1) q.2).val, by
      have := entry_newLetter_lt (w := w) hv q.1 q.2; omega⟩
  have hlane : ∀ q, meetPosition hn (lane q) = entry (w ++ v) (newLetter w v q.1) q.2 := fun q =>
    Fin.ext (by
      have := entry_newLetter_lt (w := w) hv q.1 q.2
      simp only [meetPosition, lane]
      omega)
  set φ := castNode (n := n) hlen.symm
  have hin : ∀ y : Node n (w.length + v.length),
      squeeze (inPoint (w ++ v) hn (φ y)) = inPoint w hn (proj lane y) := by
    rintro (j | ⟨c, b⟩)
    · simp [φ, castNode, proj, inPoint, squeeze, Fin.ext_iff]
    · induction c using Fin.addCases with
      | left c =>
        simp only [φ, castNode, proj, inPoint, squeeze, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Sum.elim_inr, Fin.addCases_left,
          Prod.mk.injEq]
        exact ⟨Fin.ext (by simp), entry_oldLetter c b⟩
      | right e =>
        simp only [φ, castNode, proj, inPoint, squeeze, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Sum.elim_inr, Fin.addCases_right,
          Prod.mk.injEq]
        exact ⟨Fin.ext (by simp), (hlane (e, b)).symm⟩
  have hold : ∀ z : Node n w.length,
      squeeze (outPoint (w ++ v) hn (φ (emb z))) = outPoint w hn z := by
    rintro (j | ⟨c, b⟩)
    · simp [φ, castNode, emb, outPoint, squeeze]
    · simp only [φ, castNode, emb, outPoint, squeeze, Equiv.sumCongr_apply, Sum.map_inr,
        Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, id, Prod.mk.injEq]
      exact ⟨Fin.ext (by simp), entry_oldLetter c (!b)⟩
  have hnew : ∀ (e : Fin v.length) (b : Bool),
      squeeze (outPoint (w ++ v) hn (φ (Sum.inr (Fin.natAdd w.length e, b)))) =
        inPoint w hn (Sum.inl (lane (e, !b)) : Node n w.length) := by
    intro e b
    simp only [φ, castNode, inPoint, outPoint, squeeze, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, Prod.mk.injEq]
    exact ⟨Fin.ext (by simp; omega), (hlane (e, !b)).symm⟩
  have hsucc : ∀ x y, S''.reverse.succ y = x →
      Steps (w ++ v) n (outPoint (w ++ v) hn (φ x)) (inPoint (w ++ v) hn (φ y)) := by
    rintro x y rfl
    have h := hS'.steps (φ (S''.reverse.succ y))
    have e : S'.succ (φ (S''.reverse.succ y)) = φ y := by
      have : S''.succ (S''.reverse.succ y) = y := S''.succ.apply_symm_apply y
      conv_rhs => rw [← this]
      simp [hS'', castCode, φ, castNode, Equiv.permCongr_apply]
      rcases S'.succ _ with j | ⟨c, b⟩ <;> rfl
    rwa [e] at h
  have L : Lanes S.reverse S''.reverse :=
    { lane := lane
      height := fun e => -(e.val : ℝ)
      lane_ne := fun e h => entry_ne (newLetter w v e) (by
        rw [← hlane (e, true), ← hlane (e, false), h])
      oriented_old := fun c => by
        show S'.oriented _ = S.oriented c
        rw [hS'.oriented, hS.oriented, ← sgn_oldLetter (v := v) c]
        rfl
      succ_new := fun y e b hy => by
        have h := steps_squeeze (hsucc _ _ hy)
        rw [hnew, hin] at h
        exact eq_of_steps_inPoint h .refl
      succ_old := fun y z hy => by
        have h := steps_squeeze (hsucc _ _ hy)
        rw [hold, hin] at h
        exact (Equiv.symm_apply_eq _).2 (eq_of_steps_inPoint h (hS.steps z))
      height_lt := fun e b e' b' hy => by
        have h := hsucc _ _ hy
        have hlt : ((outPoint (w ++ v) hn (φ (Sum.inr (Fin.natAdd w.length e, b)))).2 : ℕ) < n :=
          entry_newLetter_lt hv e (!b)
        have h2 := (steps_below h hlt).2
        simp only [φ, castNode, inPoint, outPoint, Equiv.sumCongr_apply, Sum.map_inr,
          Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, finCongr_apply, Fin.val_succ,
          Fin.val_castSucc, Fin.val_cast, Fin.val_natAdd] at h2
        have : (e.val : ℝ) < e'.val := by exact_mod_cast (by omega : e.val < e'.val)
        linarith }
  have h := L.topDim_eq (S''.isBounded_reverse (isBounded_castCode hlen hbd)) K
  rwa [S''.topDim_reverse, S.topDim_reverse, hS'', topDim_castCode] at h

end FloerLinks.GrigsbyNi.Braided
