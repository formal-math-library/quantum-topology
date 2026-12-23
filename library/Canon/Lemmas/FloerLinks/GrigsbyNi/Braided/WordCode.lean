/-
The strand code of a partially closed braid word.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Seam.StrandCode
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.Through

/-!
# The strand code of a partially closed braid word

The first `n` positions of a braid word on `m` strands close round a puncture, the others beside
it.  The meeting `j` with the ray is at the position `n - 1 - j`.  The segments of the code run
through the levels between the letters along verticals beside the letters and the closing arcs
of the positions from `n` on.

## Main definitions and results

* `FloerLinks.GrigsbyNi.Braided.outPoint`, `inPoint`: the points after and before a node.
* `FloerLinks.GrigsbyNi.Braided.IsWordCode`: the codes of a word.
* `FloerLinks.GrigsbyNi.Braided.exists_isWordCode`: a word whose closed positions all take part
  in letters has a code.
* `FloerLinks.GrigsbyNi.Braided.IsWordCode.rel_iff`: two segments share a circle exactly when
  their first points are joined in the smoothing of the closed word.
-/

open Grid.BraidGrid Relation

namespace FloerLinks.GrigsbyNi.Braided

open Seam Seam.StrandCode

variable {m : ℕ} (w : List (Fin (m - 1) × Bool)) {n : ℕ} (hn : n ≤ m)

/-- A level between the letters and a position. -/
abbrev Point : Type := Fin (w.length + 1) × Fin m

/-- The position of a meeting: the ray meets the open positions from the last outwards. -/
def meetPosition (j : Fin n) : Fin m := ⟨n - 1 - j, by omega⟩

/-- The position at which a passage enters its letter; the overpassage of a positive letter
comes from the upper position. -/
def entry (c : Fin w.length) (b : Bool) : Fin m := side w c (b == sgn w c)

/-- The point at which the segment of a node starts. -/
def outPoint : Node n w.length → Point w
  | .inl j => (0, meetPosition hn j)
  | .inr (c, b) => (c.succ, entry w c (!b))

/-- The point at which the segment before a node ends. -/
def inPoint : Node n w.length → Point w
  | .inl j => (Fin.last w.length, meetPosition hn j)
  | .inr (c, b) => (c.castSucc, entry w c b)

variable (n) in
/-- One step along a segment: beside a letter, or along a closing arc of a position from `n` on. -/
inductive Step : Point w → Point w → Prop
  /-- The vertical beside a letter. -/
  | vertical (t : Fin w.length) (k : Fin m) (hlo : k ≠ lo w t) (hhi : k ≠ hi w t) :
      Step (t.castSucc, k) (t.succ, k)
  /-- A closing arc. -/
  | closing (k : Fin m) (h : n ≤ k) : Step (Fin.last w.length, k) (0, k)

variable (n) in
/-- Steps along a segment. -/
abbrev Steps : Point w → Point w → Prop := ReflTransGen (Step w n)

variable {w} {hn}

/-- The meetings are at different positions below `n`. -/
theorem meetPosition_injective : Function.Injective (meetPosition hn) := fun a b h =>
  Fin.ext (by have := congrArg Fin.val h; simp only [meetPosition] at this; omega)

/-- Every position below `n` has a meeting. -/
theorem exists_meetPosition_eq {k : Fin m} (h : (k : ℕ) < n) : ∃ j, meetPosition hn j = k :=
  ⟨⟨n - 1 - k, by omega⟩, Fin.ext (by simp only [meetPosition]; omega)⟩

/-- A meeting lies below `n`. -/
theorem meetPosition_lt (j : Fin n) : (meetPosition hn j : ℕ) < n := by
  simp only [meetPosition]; omega

/-- The entries of a letter are its two positions. -/
theorem entry_eq (c : Fin w.length) (b : Bool) : entry w c b = lo w c ∨ entry w c b = hi w c := by
  unfold entry side; split_ifs <;> simp

/-- The two passages enter at different positions. -/
theorem entry_ne (c : Fin w.length) : entry w c true ≠ entry w c false := by
  have h := lo_ne_hi w c
  cases hs : sgn w c <;> simp [entry, side, hs, h, h.symm]

/-- The passages are told apart by their entries. -/
theorem entry_injective (c : Fin w.length) : Function.Injective (entry w c) := by
  rintro (_ | _) (_ | _) h <;> first | rfl | exact absurd h (entry_ne c) |
    exact absurd h.symm (entry_ne c)

/-- Each position of a letter is the entry of a passage. -/
theorem exists_entry_eq {c : Fin w.length} {k : Fin m} (h : k = lo w c ∨ k = hi w c) :
    ∃ b, entry w c b = k := by
  rcases h with rfl | rfl
  · exact ⟨!sgn w c, by cases hs : sgn w c <;> simp [entry, side, hs]⟩
  · exact ⟨sgn w c, by simp [entry, side]⟩

/-- A point is reached by one step from one point only. -/
theorem Step.left_unique {x y z : Point w} (h : Step w n x z) (h' : Step w n y z) : x = y := by
  cases h with
  | vertical t k hlo hhi =>
    generalize hz : ((t.succ, k) : Point w) = z at h'
    cases h' with
    | vertical t' k' =>
      simp only [Prod.mk.injEq, Fin.succ_inj] at hz
      rw [hz.1, hz.2]
    | closing => simp [Fin.succ_ne_zero] at hz
  | closing k hk =>
    generalize hz : ((0, k) : Point w) = z at h'
    cases h' with
    | vertical t' => simp [(Fin.succ_ne_zero t').symm] at hz
    | closing k' =>
      simp only [Prod.mk.injEq, true_and] at hz
      rw [hz]

/-- From a point one step leads to one point only. -/
theorem Step.right_unique {x y z : Point w} (h : Step w n x y) (h' : Step w n x z) : y = z := by
  cases h with
  | vertical t k hlo hhi =>
    generalize hx : ((t.castSucc, k) : Point w) = x at h'
    cases h' with
    | vertical t' k' =>
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at hx
      rw [hx.1, hx.2]
    | closing => simp [(Fin.castSucc_lt_last t).ne] at hx
  | closing k hk =>
    generalize hx : ((Fin.last w.length, k) : Point w) = x at h'
    cases h' with
    | vertical t' => simp [(Fin.castSucc_lt_last t').ne'] at hx
    | closing k' =>
      simp only [Prod.mk.injEq, true_and] at hx
      rw [hx]

/-- No step leads to the start of a segment. -/
theorem not_step_outPoint (q : Node n w.length) (x : Point w) : ¬ Step w n x (outPoint w hn q) := by
  intro h
  generalize hy : outPoint w hn q = y at h
  cases h with
  | vertical t k hlo hhi =>
    rcases q with j | ⟨c, b⟩ <;> simp only [outPoint, Prod.mk.injEq] at hy
    · exact Fin.succ_ne_zero t hy.1.symm
    · obtain ⟨h1, rfl⟩ := hy
      obtain rfl := Fin.succ_inj.1 h1
      exact (entry_eq c (!b)).elim hlo hhi
  | closing k hk =>
    rcases q with j | ⟨c, b⟩ <;> simp only [outPoint, Prod.mk.injEq] at hy
    · exact absurd (hy.2 ▸ meetPosition_lt j) (not_lt.2 hk)
    · exact Fin.succ_ne_zero c hy.1

/-- No step leaves the end of a segment. -/
theorem not_inPoint_step (q : Node n w.length) (x : Point w) : ¬ Step w n (inPoint w hn q) x := by
  intro h
  generalize hy : inPoint w hn q = y at h
  cases h with
  | vertical t k hlo hhi =>
    rcases q with j | ⟨c, b⟩ <;> simp only [inPoint, Prod.mk.injEq] at hy
    · exact (Fin.castSucc_lt_last t).ne' hy.1
    · obtain ⟨h1, rfl⟩ := hy
      obtain rfl := Fin.castSucc_inj.1 h1
      exact (entry_eq c b).elim hlo hhi
  | closing k hk =>
    rcases q with j | ⟨c, b⟩ <;> simp only [inPoint, Prod.mk.injEq] at hy
    · exact absurd (hy.2 ▸ meetPosition_lt j) (not_lt.2 hk)
    · exact (Fin.castSucc_lt_last c).ne hy.1

/-- Different nodes start different segments. -/
theorem outPoint_injective : Function.Injective (outPoint w hn (n := n)) := by
  rintro (j | ⟨c, b⟩) (j' | ⟨c', b'⟩) h <;> simp only [outPoint, Prod.mk.injEq] at h
  · rw [meetPosition_injective h.2]
  · exact absurd h.1.symm (Fin.succ_ne_zero _)
  · exact absurd h.1 (Fin.succ_ne_zero _)
  · obtain rfl := Fin.succ_inj.1 h.1
    simpa using entry_injective c h.2

/-- Different nodes end different segments. -/
theorem inPoint_injective : Function.Injective (inPoint w hn (n := n)) := by
  rintro (j | ⟨c, b⟩) (j' | ⟨c', b'⟩) h <;> simp only [inPoint, Prod.mk.injEq] at h
  · rw [meetPosition_injective h.2]
  · exact absurd h.1.symm (Fin.castSucc_lt_last _).ne
  · exact absurd h.1 (Fin.castSucc_lt_last _).ne
  · obtain rfl := Fin.castSucc_inj.1 h.1
    rw [entry_injective c h.2]

/-- The segments that reach one point are one segment. -/
theorem eq_of_steps {q q' : Node n w.length} {x : Point w} (h : Steps w n (outPoint w hn q) x)
    (h' : Steps w n (outPoint w hn q') x) : q = q' := by
  induction h with
  | refl =>
    rcases ReflTransGen.cases_tail h' with he | ⟨y, -, hy⟩
    · exact outPoint_injective he
    · exact absurd hy (not_step_outPoint q y)
  | @tail y z _ hyz ih =>
    rcases ReflTransGen.cases_tail h' with he | ⟨y', hy', hstep⟩
    · exact absurd (he ▸ hyz) (not_step_outPoint q' y)
    · exact ih (hyz.left_unique hstep ▸ hy')

/-- The segments that end at one point end there together. -/
theorem eq_of_steps_inPoint {q q' : Node n w.length} {x : Point w}
    (h : Steps w n x (inPoint w hn q)) (h' : Steps w n x (inPoint w hn q')) : q = q' := by
  induction h using ReflTransGen.head_induction_on with
  | refl =>
    rcases ReflTransGen.cases_head h' with he | ⟨y, hy, -⟩
    · exact inPoint_injective he
    · exact absurd hy (not_inPoint_step q y)
  | @head y z hyz _ ih =>
    rcases ReflTransGen.cases_head h' with he | ⟨y', hstep, hy'⟩
    · exact absurd (he ▸ hyz) (not_inPoint_step q' z)
    · exact ih (hyz.right_unique hstep ▸ hy')

/-- From the level `t` a position reaches the end of a segment or the last level untouched. -/
theorem steps_up (k : Fin m) (t : Fin (w.length + 1)) :
    (∃ q : Node n w.length, Steps w n (t, k) (inPoint w hn q)) ∨
      Steps w n (t, k) (Fin.last w.length, k) ∧
        ∀ c : Fin w.length, t.val ≤ c → k ≠ lo w c ∧ k ≠ hi w c := by
  induction t using Fin.reverseInduction with
  | last => exact Or.inr ⟨.refl, fun c hc => absurd c.isLt (by simp only [Fin.val_last] at hc; omega)⟩
  | cast t ih =>
    by_cases hk : k = lo w t ∨ k = hi w t
    · obtain ⟨b, rfl⟩ := exists_entry_eq hk
      exact Or.inl ⟨.inr (t, b), .refl⟩
    rw [not_or] at hk
    have hs : Step w n (t.castSucc, k) (t.succ, k) := .vertical t k hk.1 hk.2
    rcases ih with ⟨q, hq⟩ | ⟨hl, hu⟩
    · exact Or.inl ⟨q, hq.head hs⟩
    · refine Or.inr ⟨hl.head hs, fun c hc => ?_⟩
      rcases eq_or_lt_of_le (show t.val ≤ c from hc) with he | hlt
      · rwa [← show t = c from Fin.ext he]
      · exact hu c (by simpa using hlt)

/-- To the level `t` a position is reached from the start of a segment or from level `0`. -/
theorem steps_down (k : Fin m) (t : Fin (w.length + 1)) :
    (∃ q : Node n w.length, Steps w n (outPoint w hn q) (t, k)) ∨
      Steps w n (0, k) (t, k) ∧
        ∀ c : Fin w.length, c.val < t.val → k ≠ lo w c ∧ k ≠ hi w c := by
  induction t using Fin.induction with
  | zero => exact Or.inr ⟨.refl, fun c hc => absurd hc (by simp)⟩
  | succ t ih =>
    by_cases hk : k = lo w t ∨ k = hi w t
    · obtain ⟨b, rfl⟩ := exists_entry_eq hk
      exact Or.inl ⟨.inr (t, !b), by simp only [outPoint, Bool.not_not]; exact .refl⟩
    rw [not_or] at hk
    have hs : Step w n (t.castSucc, k) (t.succ, k) := .vertical t k hk.1 hk.2
    rcases ih with ⟨q, hq⟩ | ⟨hl, hu⟩
    · exact Or.inl ⟨q, hq.tail hs⟩
    · refine Or.inr ⟨hl.tail hs, fun c hc => ?_⟩
      rcases eq_or_lt_of_le (show c.val ≤ t from Nat.lt_succ_iff.1 hc) with he | hlt
      · rwa [show c = t from Fin.ext he]
      · exact hu c (by simpa using hlt)

variable (w n) in
/-- Every position from `n` on takes part in a letter. -/
def IsTouched : Prop := ∀ k : Fin m, n ≤ k → ∃ t, k = lo w t ∨ k = hi w t

/-- Every point is on the segment of a node. -/
theorem exists_steps_to (ht : IsTouched w n) (x : Point w) :
    ∃ q : Node n w.length, Steps w n (outPoint w hn q) x := by
  obtain ⟨t, k⟩ := x
  rcases steps_down (n := n) (hn := hn) k t with h | ⟨h0, hu⟩
  · exact h
  rcases lt_or_ge (k : ℕ) n with hk | hk
  · obtain ⟨j, rfl⟩ := exists_meetPosition_eq (hn := hn) hk
    exact ⟨.inl j, h0⟩
  rcases steps_down (n := n) (hn := hn) k (Fin.last w.length) with ⟨q, hq⟩ | ⟨-, hl⟩
  · exact ⟨q, (hq.tail (.closing k hk)).trans h0⟩
  · obtain ⟨c, hc⟩ := ht k hk
    exact absurd hc (not_or.2 (hl c (by simp)))

/-- Every point is before the end of a segment. -/
theorem exists_steps_from (ht : IsTouched w n) (x : Point w) :
    ∃ q : Node n w.length, Steps w n x (inPoint w hn q) := by
  obtain ⟨t, k⟩ := x
  rcases steps_up (n := n) (hn := hn) k t with h | ⟨hL, hu⟩
  · exact h
  rcases lt_or_ge (k : ℕ) n with hk | hk
  · obtain ⟨j, rfl⟩ := exists_meetPosition_eq (hn := hn) hk
    exact ⟨.inl j, hL⟩
  rcases steps_up (n := n) (hn := hn) k 0 with ⟨q, hq⟩ | ⟨-, hl⟩
  · exact ⟨q, hL.trans (hq.head (.closing k hk))⟩
  · obtain ⟨c, hc⟩ := ht k hk
    exact absurd hc (not_or.2 (hl c (by simp)))

variable (w hn) in
/-- A strand code is a code of the word: it smooths along the strands the negative letters in
the state `true` and the positive ones in the state `false`, and the segment of every node leads
to the next node. -/
structure IsWordCode (S : StrandCode n w.length) : Prop where
  /-- The smoothing along the strands. -/
  oriented : ∀ c, S.oriented c = !sgn w c
  /-- The segment from a node to the next. -/
  steps : ∀ q, Steps w n (outPoint w hn q) (inPoint w hn (S.succ q))
  /-- Every point lies on a segment. -/
  covered : ∀ x : Point w, ∃ q : Node n w.length, Steps w n (outPoint w hn q) x

/-- **A word has a code.** -/
theorem exists_isWordCode (ht : IsTouched w n) : ∃ S, IsWordCode w hn S := by
  choose f hf using fun q : Node n w.length => exists_steps_from (hn := hn) ht (outPoint w hn q)
  have hinj : Function.Injective f := fun a b h => by
    have h' := hf b
    rw [← h] at h'
    exact eq_of_steps (hf a) h'
  exact ⟨⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hinj), fun c => !sgn w c⟩,
    fun c => rfl, hf, exists_steps_to ht⟩

variable (w n) in
/-- The letters turned by a state. -/
def turned (S : StrandCode n w.length) (s : Fin w.length → Bool) : Fin w.length → Bool :=
  fun c => s c != S.oriented c

namespace IsWordCode

variable {S : StrandCode n w.length} (h : IsWordCode w hn S)
include h

/-- The segment before a node ends at it. -/
theorem steps_inSeg (q : Node n w.length) :
    Steps w n (outPoint w hn (S.inSeg q)) (inPoint w hn q) := by
  simpa [S.succ_inSeg] using h.steps (S.inSeg q)

omit h in
/-- A step along a segment is a join of every state. -/
theorem eqvGen_of_steps (R : Fin w.length → Bool) {x y : Point w} (hxy : Steps w n x y) :
    EqvGen (StateJoin w 0 R) x y := by
  induction hxy with
  | refl => exact .refl _
  | tail _ hs ih =>
    refine .trans _ _ _ ih ?_
    cases hs with
    | vertical t k h1 h2 => exact .rel _ _ (.vertical t k fun hk => by simp [h1, h2] at hk)
    | closing k hk => exact .symm _ _ (.rel _ _ (.closing k (Nat.zero_le _)))

/-- An elementary join of segments is a join of points. -/
theorem eqvGen_of_link {s : Fin w.length → Bool} {z z' : Node n w.length}
    (hl : S.Link s z z') :
    EqvGen (StateJoin w 0 (turned w n S s)) (outPoint w hn z) (outPoint w hn z') := by
  set R := turned w n S s
  have hin : ∀ q, EqvGen (StateJoin w 0 R) (outPoint w hn (S.inSeg q)) (inPoint w hn q) :=
    fun q => eqvGen_of_steps R (h.steps_inSeg q)
  cases hl with
  | hit j =>
    exact .trans _ _ _ (hin _) (.symm _ _ (.rel _ _ (.closing _ (Nat.zero_le _))))
  | straight c b hc =>
    refine .trans _ _ _ (hin _) (.rel _ _ ?_)
    simp only [inPoint, outPoint, Bool.not_not]
    exact .vertical c _ fun _ => by simp [R, turned, hc]
  | turnedIn c hc =>
    have hR : R c = true := by simpa [R, turned] using hc
    refine .trans _ _ _ (hin _) (.trans _ _ _ ?_ (.symm _ _ (hin _)))
    simp only [inPoint, entry, side]
    cases sgn w c
    · exact .rel _ _ (.lower c hR)
    · exact .symm _ _ (.rel _ _ (.lower c hR))
  | turnedOut c hc =>
    have hR : R c = true := by simpa [R, turned] using hc
    simp only [outPoint, entry, side]
    cases sgn w c
    · exact .symm _ _ (.rel _ _ (.upper c hR))
    · exact .rel _ _ (.upper c hR)

/-- **Two segments share a circle exactly when their first points are joined in the smoothing of
the closed word.** -/
theorem rel_iff (s : Fin w.length → Bool) (z z' : Node n w.length) :
    S.Rel s z z' ↔
      EqvGen (StateJoin w 0 (turned w n S s)) (outPoint w hn z) (outPoint w hn z') := by
  set R := turned w n S s
  constructor
  · intro hz
    induction hz with
    | rel a b hab => exact h.eqvGen_of_link hab
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · intro hz
    choose seg hseg using h.covered
    have hout : ∀ q, seg (outPoint w hn q) = q := fun q => eq_of_steps (hseg _) .refl
    have hend : ∀ q, seg (inPoint w hn q) = S.inSeg q := fun q =>
      eq_of_steps (hseg _) (h.steps_inSeg q)
    have hsame : ∀ x y, Step w n x y → seg x = seg y := fun x y hxy =>
      eq_of_steps ((hseg x).tail hxy) (hseg y)
    have hentry : ∀ (c : Fin w.length) (b : Bool),
        S.inSeg (Sum.inr (c, b)) = seg (c.castSucc, entry w c b) ∧
          (Sum.inr (c, b) : Node n w.length) = seg (c.succ, entry w c (!b)) := fun c b =>
      ⟨(hend (Sum.inr (c, b))).symm, (hout (Sum.inr (c, b))).symm⟩
    have hlo : ∀ c : Fin w.length, lo w c = entry w c (!sgn w c) := fun c => by
      cases hs : sgn w c <;> simp [entry, side, hs]
    have hhi : ∀ c : Fin w.length, hi w c = entry w c (sgn w c) := fun c => by
      simp [entry, side]
    suffices key : ∀ x y, EqvGen (StateJoin w 0 R) x y → S.Rel s (seg x) (seg y) by
      simpa [hout] using key _ _ hz
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      cases hxy with
      | vertical t k hk =>
        by_cases hmem : k = lo w t ∨ k = hi w t
        · have hR : s t = S.oriented t := by
            simpa [R, turned] using hk (by simpa using hmem)
          obtain ⟨b, rfl⟩ := exists_entry_eq hmem
          rw [← (hentry t b).1]
          have h2 := (hentry t (!b)).2
          rw [Bool.not_not] at h2
          rw [← h2]
          exact .rel _ _ (.straight t b hR)
        · rw [not_or] at hmem
          rw [hsame _ _ (.vertical t k hmem.1 hmem.2)]
          exact .refl _
      | lower t ht =>
        have hR : s t ≠ S.oriented t := by simpa [R, turned] using ht
        have h1 := (hentry t true).1
        have h2 := (hentry t false).1
        rw [hlo, hhi]
        cases hs : sgn w t
        · simp only [Bool.not_false, ← h1, ← h2]
          exact .rel _ _ (.turnedIn t hR)
        · simp only [Bool.not_true, ← h1, ← h2]
          exact .symm _ _ (.rel _ _ (.turnedIn t hR))
      | upper t ht =>
        have hR : s t ≠ S.oriented t := by simpa [R, turned] using ht
        have h1 := (hentry t true).2
        have h2 := (hentry t false).2
        simp only [Bool.not_true, Bool.not_false] at h1 h2
        rw [hlo, hhi]
        cases hs : sgn w t
        · simp only [Bool.not_false, ← h1, ← h2]
          exact .symm _ _ (.rel _ _ (.turnedOut t hR))
        · simp only [Bool.not_true, ← h1, ← h2]
          exact .rel _ _ (.turnedOut t hR)
      | closing k hk =>
        rcases lt_or_ge (k : ℕ) n with hkn | hkn
        · obtain ⟨j, rfl⟩ := exists_meetPosition_eq (hn := hn) hkn
          have h1 : seg ((0, meetPosition hn j) : Point w) = Sum.inl j := hout (Sum.inl j)
          have h2 : seg ((Fin.last w.length, meetPosition hn j) : Point w) =
              S.inSeg (Sum.inl j) := hend (Sum.inl j)
          rw [h1, h2]
          exact .symm _ _ (.rel _ _ (.hit j))
        · rw [hsame _ _ (.closing k hkn)]
          exact .refl _
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

end IsWordCode

end FloerLinks.GrigsbyNi.Braided
