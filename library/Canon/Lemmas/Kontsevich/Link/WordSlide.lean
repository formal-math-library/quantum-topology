/-
Moving a foot of a chord of a word over a critical point of a component of a link.
-/
import Canon.Lemmas.Kontsevich.Link.WordTip
import Canon.Lemmas.ChordDiagram.EndpointsOrder

/-!
# A foot of a chord slides over a critical point of a link picture

Two consecutive edges of a component of a Morse link with opposite directions meet at a critical
point of the height.  If a chord of a word has a foot on the first of them and no chord between
it and the critical point touches either edge, then the foot may be pushed over the critical
point onto the second edge: it was the last foot on the first edge and becomes the first foot on
the second, so the cyclic order of the feet on the circle of the component, and with it the
chord diagram, is the same, while the sign of the word changes, because one foot changes its
direction.

## Main results

* `Kontsevich.LinkInvariance.wordDiagram_update_swap`: exchanging the two ends of a chord of a
  word does not change the chord diagram of the word.
* `Kontsevich.LinkInvariance.wordDiagram_slide_tip`: the chord diagram is kept and the sign is
  reversed.
-/

open ChordDiagram

namespace Kontsevich

namespace LinkInvariance

open Invariance LinkPicture

variable {c m k : ℕ}

/-! ### The circle of a component cut at the start of an edge -/

/-- The chord diagram of the feet of a word may be read, on the circle of the edge `e`, from the
start of `e`: the feet on the edges of the component of `e` that come before `e` are put behind
all the others. -/
private theorem ofEndpoints_footCoord_from (up : Fin c → Bool) (comp : Fin c → Fin k)
    (rank : Fin c → ℕ) (hrank : ∀ a, rank a < c) (f : Fin m → Bool → Fin c) (e : Fin c) :
    ofEndpoints (fun i b => (comp (f i b),
        footCoord up rank m i (f i b) +
          if comp (f i b) = comp e ∧ rank (f i b) < rank e then (c : ℝ) else 0)) =
      ofEndpoints fun i b => (comp (f i b), footCoord up rank m i (f i b)) := by
  have hc : (0 : ℝ) < c := by exact_mod_cast Fin.pos e
  have hX : ∀ (i : Fin m) (b : Bool),
      footCoord up rank m i (f i b) ∈ Set.Ico (0 : ℝ) (0 + c) := by
    intro i b
    have h := footCoord_mem up rank i.2 (f i b)
    have h1 : ((rank (f i b) : ℕ) : ℝ) + 1 ≤ c := by exact_mod_cast hrank (f i b)
    have h0 : (0 : ℝ) ≤ ((rank (f i b) : ℕ) : ℝ) := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith⟩
  have h0 : ∀ (i : Fin m) (b : Bool),
      toIcoMod hc 0 (footCoord up rank m i (f i b)) = footCoord up rank m i (f i b) :=
    fun i b => (toIcoMod_eq_self hc).2 (hX i b)
  have h := ofEndpoints_toIcoMod hc (fun i b => (comp (f i b), footCoord up rank m i (f i b)))
    fun a => if a = comp e then (rank e : ℝ) else 0
  have h' : (fun (i : Fin m) (b : Bool) =>
        (comp (f i b), toIcoMod hc 0 (footCoord up rank m i (f i b)))) =
      fun i b => (comp (f i b), footCoord up rank m i (f i b)) := by
    funext i b
    rw [h0]
  rw [← h', ← h]
  congr 1
  funext i b
  refine Prod.ext rfl ?_
  show footCoord up rank m i (f i b) +
      (if comp (f i b) = comp e ∧ rank (f i b) < rank e then (c : ℝ) else 0) =
    toIcoMod hc (if comp (f i b) = comp e then (rank e : ℝ) else 0)
      (footCoord up rank m i (f i b))
  have hy := footCoord_mem up rank i.2 (f i b)
  by_cases hce : comp (f i b) = comp e
  · rw [if_pos hce, toIcoMod_eq_ite hc (Nat.cast_nonneg _) (by exact_mod_cast hrank e), h0]
    by_cases hlt : rank (f i b) < rank e
    · have h1 : ((rank (f i b) : ℕ) : ℝ) + 1 ≤ (rank e : ℕ) := by exact_mod_cast hlt
      rw [if_pos ⟨hce, hlt⟩, if_pos (by linarith)]
    · have h1 : ((rank e : ℕ) : ℝ) ≤ (rank (f i b) : ℕ) := by exact_mod_cast not_lt.1 hlt
      rw [if_neg (fun h => hlt h.2), if_neg (by linarith), add_zero]
  · rw [if_neg hce, if_neg (fun h => hce h.1), h0, add_zero]

/-- Moving one foot along its circle without passing another foot does not change the chord
diagram. -/
private theorem ofEndpoints_move_foot (C : Fin m → Bool → Fin k) (X X' : Fin m → Bool → ℝ)
    (j : Fin m) (s : Bool) (hrest : ∀ i b, (i, b) ≠ (j, s) → X' i b = X i b)
    (hsep : ∀ i b, (i, b) ≠ (j, s) → C i b = C j s →
      (X i b < X j s ∧ X i b < X' j s) ∨ (X j s < X i b ∧ X' j s < X i b)) :
    ofEndpoints (fun i b => (C i b, X' i b)) = ofEndpoints fun i b => (C i b, X i b) := by
  refine ofEndpoints_congr (fun _ _ => rfl) fun i b i' b' hC => ?_
  have hC' : C i b = C i' b' := hC
  show X' i b ≤ X' i' b' ↔ X i b ≤ X i' b'
  by_cases h1 : (i, b) = (j, s) <;> by_cases h2 : (i', b') = (j, s)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    simp
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    rw [hrest i' b' h2]
    rcases hsep i' b' h2 hC'.symm with h | h
    · exact ⟨fun h' => absurd h' (not_le.2 h.2), fun h' => absurd h' (not_le.2 h.1)⟩
    · exact ⟨fun _ => h.1.le, fun _ => h.2.le⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rw [hrest i b h1]
    rcases hsep i b h1 hC' with h | h
    · exact ⟨fun _ => h.1.le, fun _ => h.2.le⟩
    · exact ⟨fun h' => absurd h' (not_le.2 h.2), fun h' => absurd h' (not_le.2 h.1)⟩
  · rw [hrest i b h1, hrest i' b' h2]

/-! ### The edges of a component counted from the edge of the foot -/

section Picture

variable {M : LinkPicture k} (hmem : ∀ e i, e ∈ M.order i ↔ M.comp e = i)
  (hnd : ∀ i, (M.order i).Nodup)
include hmem hnd

/-- Counted from the edge `e`, the next edge of the component comes after `e`. -/
private theorem succ_add_ite (e : Fin M.c) (hne : M.succ e ≠ e) :
    (M.rank e : ℝ) + 1 ≤ (M.rank (M.succ e) : ℝ) +
      (if M.comp (M.succ e) = M.comp e ∧ M.rank (M.succ e) < M.rank e then (M.c : ℝ) else 0) := by
  have h1 := rank_succ hmem hnd e
  have h2 : M.rank (M.succ e) ≠ M.rank e :=
    fun h0 => hne (eq_of_comp_eq_of_rank_eq hmem (comp_succ hmem hnd e) h0)
  have h3 := length_order_le hnd (M.comp e)
  have h : M.rank e + 1 ≤ M.rank (M.succ e) +
      (if M.comp (M.succ e) = M.comp e ∧ M.rank (M.succ e) < M.rank e then M.c else 0) := by
    simp only [comp_succ hmem hnd e, true_and]
    split_ifs at h1 ⊢ <;> omega
  have h' := Nat.cast_le (α := ℝ).2 h
  push_cast at h'
  exact h'

/-- Counted from the edge `e`, every edge of the component other than `e` and the next one comes
after these two. -/
private theorem succ_add_ite_add_one_le (e a : Fin M.c) (hc : M.comp a = M.comp e) (ha : a ≠ e)
    (ha' : a ≠ M.succ e) :
    (M.rank (M.succ e) : ℝ) +
        (if M.comp (M.succ e) = M.comp e ∧ M.rank (M.succ e) < M.rank e then (M.c : ℝ) else 0) +
        1 ≤
      (M.rank a : ℝ) + (if M.comp a = M.comp e ∧ M.rank a < M.rank e then (M.c : ℝ) else 0) := by
  have h1 := rank_succ hmem hnd e
  have h2 : M.rank a ≠ M.rank e := fun h0 => ha (eq_of_comp_eq_of_rank_eq hmem hc h0)
  have h3 : M.rank a ≠ M.rank (M.succ e) :=
    fun h0 => ha' (eq_of_comp_eq_of_rank_eq hmem (hc.trans (comp_succ hmem hnd e).symm) h0)
  have h4 := rank_lt_length hmem e
  have h5 : M.rank a < (M.order (M.comp e)).length := by
    rw [← hc]
    exact rank_lt_length hmem a
  have h6 := length_order_le hnd (M.comp e)
  have h : M.rank (M.succ e) +
        (if M.comp (M.succ e) = M.comp e ∧ M.rank (M.succ e) < M.rank e then M.c else 0) + 1 ≤
      M.rank a + (if M.comp a = M.comp e ∧ M.rank a < M.rank e then M.c else 0) := by
    simp only [comp_succ hmem hnd e, hc, true_and]
    split_ifs at h1 ⊢ <;> omega
  have h' := Nat.cast_le (α := ℝ).2 h
  push_cast at h'
  exact h'

/-! ### The slide -/

/-- The slide for feet given by their edges: if the foot `s` of the chord `j` goes from the edge
`e` to the next edge of its component, of the opposite direction, and every other foot on these
two edges belongs to a chord on the far side of the critical point between them, then the chord
diagram is the same. -/
private theorem ofEndpoints_footCoord_slide (f f' : Fin m → Bool → Fin M.c)
    (e : Fin M.c) (j : Fin m) (s : Bool) (halt : M.up (M.succ e) = !M.up e)
    (hj : f j s = e) (hj' : f' j s = M.succ e)
    (hrest : ∀ i b, (i, b) ≠ (j, s) → f' i b = f i b)
    (hside : ∀ i b, (i, b) ≠ (j, s) → f i b = e ∨ f i b = M.succ e →
      if M.up e then j < i else i < j) :
    ofEndpoints (fun i b => (M.comp (f' i b), footCoord M.up M.rank m i (f' i b))) =
      ofEndpoints fun i b => (M.comp (f i b), footCoord M.up M.rank m i (f i b)) := by
  have hne : M.succ e ≠ e := succ_ne_self_of_up halt
  have hcomp := comp_succ hmem hnd e
  have hrot := succ_add_ite hmem hnd e hne
  have hp := footCoord_mem M.up M.rank j.2 e
  have hp' := footCoord_mem M.up M.rank j.2 (M.succ e)
  have hee : ¬ (M.comp e = M.comp e ∧ M.rank e < M.rank e) := fun h0 => lt_irrefl _ h0.2
  -- the moved foot stays on its circle
  have hC : ∀ i b, M.comp (f' i b) = M.comp (f i b) := by
    intro i b
    by_cases h : (i, b) = (j, s)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [hj, hj', hcomp]
    · rw [hrest i b h]
  rw [← ofEndpoints_footCoord_from M.up M.comp M.rank (rank_lt hmem hnd) f e,
    ← ofEndpoints_footCoord_from M.up M.comp M.rank (rank_lt hmem hnd) f' e]
  simp only [hC]
  refine ofEndpoints_move_foot (fun i b => M.comp (f i b)) _ _ j s (fun i b h => ?_)
    fun i b h hcirc => ?_
  · show footCoord M.up M.rank m i (f' i b) +
        (if M.comp (f i b) = M.comp e ∧ M.rank (f' i b) < M.rank e then (M.c : ℝ) else 0) =
      footCoord M.up M.rank m i (f i b) +
        (if M.comp (f i b) = M.comp e ∧ M.rank (f i b) < M.rank e then (M.c : ℝ) else 0)
    rw [hrest i b h]
  · have hcirc' : M.comp (f i b) = M.comp e := by
      have h0 : M.comp (f i b) = M.comp (f j s) := hcirc
      rw [h0, hj]
    show (footCoord M.up M.rank m i (f i b) +
            (if M.comp (f i b) = M.comp e ∧ M.rank (f i b) < M.rank e then (M.c : ℝ) else 0) <
          footCoord M.up M.rank m j (f j s) +
            (if M.comp (f j s) = M.comp e ∧ M.rank (f j s) < M.rank e then (M.c : ℝ) else 0) ∧
        footCoord M.up M.rank m i (f i b) +
            (if M.comp (f i b) = M.comp e ∧ M.rank (f i b) < M.rank e then (M.c : ℝ) else 0) <
          footCoord M.up M.rank m j (f' j s) +
            (if M.comp (f j s) = M.comp e ∧ M.rank (f' j s) < M.rank e
              then (M.c : ℝ) else 0)) ∨
      (footCoord M.up M.rank m j (f j s) +
            (if M.comp (f j s) = M.comp e ∧ M.rank (f j s) < M.rank e then (M.c : ℝ) else 0) <
          footCoord M.up M.rank m i (f i b) +
            (if M.comp (f i b) = M.comp e ∧ M.rank (f i b) < M.rank e then (M.c : ℝ) else 0) ∧
        footCoord M.up M.rank m j (f' j s) +
            (if M.comp (f j s) = M.comp e ∧ M.rank (f' j s) < M.rank e
              then (M.c : ℝ) else 0) <
          footCoord M.up M.rank m i (f i b) +
            (if M.comp (f i b) = M.comp e ∧ M.rank (f i b) < M.rank e then (M.c : ℝ) else 0))
    rw [hj, hj', if_neg hee, add_zero]
    have hrot' : (M.rank e : ℝ) + 1 ≤ (M.rank (M.succ e) : ℝ) +
        (if M.comp e = M.comp e ∧ M.rank (M.succ e) < M.rank e then (M.c : ℝ) else 0) := by
      rw [hcomp] at hrot
      exact hrot
    have hy := footCoord_mem M.up M.rank i.2 (f i b)
    by_cases h1 : f i b = e
    · have hs := hside i b h (Or.inl h1)
      rw [h1, if_neg hee, add_zero]
      have hy' := footCoord_mem M.up M.rank i.2 e
      refine Or.inl ⟨(footCoord_lt_iff M.up M.rank m i j e).2 ?_, by linarith⟩
      cases hu : M.up e
      · rw [hu] at hs
        simpa using hs
      · rw [hu] at hs
        simpa using hs
    · by_cases h2 : f i b = M.succ e
      · have hs := hside i b h (Or.inr h2)
        rw [h2, hcomp]
        have hy' := footCoord_mem M.up M.rank i.2 (M.succ e)
        have hlt : footCoord M.up M.rank m j (M.succ e) <
            footCoord M.up M.rank m i (M.succ e) := by
          refine (footCoord_lt_iff M.up M.rank m j i (M.succ e)).2 ?_
          rw [halt]
          cases hu : M.up e
          · rw [hu] at hs
            simpa using hs
          · rw [hu] at hs
            simpa using hs
        exact Or.inr ⟨by linarith, by linarith⟩
      · have h3 := succ_add_ite_add_one_le hmem hnd e (f i b) hcirc' h1 h2
        rw [hcomp] at h3
        exact Or.inr ⟨by linarith, by linarith⟩

omit hnd in
/-- Exchanging the two ends of a chord of a word does not change the diagram of the word. -/
theorem wordDiagram_update_swap (w : Fin m → Fin M.c × Fin M.c)
    (hw : ∀ i, (w i).1 ≠ (w i).2) (j : Fin m) :
    wordDiagram M.up M.comp M.rank (Function.update w j ((w j).2, (w j).1)) =
      wordDiagram M.up M.comp M.rank w := by
  have h := ofEndpoints_relabel
    (fun i b => (M.comp (bif b then (w i).2 else (w i).1),
      footCoord M.up M.rank m i (bif b then (w i).2 else (w i).1)))
    (wordFeet_injective hmem w hw) 1 (fun i => decide (i = j))
  unfold wordDiagram
  rw [← h]
  congr 1
  funext i b
  by_cases hi : i = j
  · subst hi
    cases b <;> simp
  · cases b <;> simp [hi]

/-- The slide when the moved foot is the same end, the first (`s = false`) or the second
(`s = true`), of the chord in both words. -/
private theorem wordDiagram_slide_aligned (w w' : Fin m → Fin M.c × Fin M.c)
    (e x : Fin M.c) (j : Fin m) (s : Bool) (halt : M.up (M.succ e) = !M.up e)
    (hx : x ≠ e) (hx' : x ≠ M.succ e)
    (hj : w j = bif s then (x, e) else (e, x))
    (hj' : w' j = bif s then (x, M.succ e) else (M.succ e, x))
    (hrest : ∀ i, i ≠ j → w' i = w i)
    (hfree : ∀ i, (if M.up e then i < j else j < i) →
      (w i).1 ≠ e ∧ (w i).2 ≠ e ∧ (w i).1 ≠ M.succ e ∧ (w i).2 ≠ M.succ e) :
    wordDiagram M.up M.comp M.rank w' = wordDiagram M.up M.comp M.rank w := by
  have hother : ∀ b, (j, b) ≠ (j, s) → (bif b then (w j).2 else (w j).1) = x := by
    intro b hb
    rw [hj]
    cases b <;> cases s <;> first | rfl | exact absurd rfl hb
  refine ofEndpoints_footCoord_slide hmem hnd (fun i b => bif b then (w i).2 else (w i).1)
    (fun i b => bif b then (w' i).2 else (w' i).1) e j s halt ?_ ?_ (fun i b h => ?_)
    fun i b h hmem' => ?_
  · show (bif s then (w j).2 else (w j).1) = e
    rw [hj]
    cases s <;> rfl
  · show (bif s then (w' j).2 else (w' j).1) = M.succ e
    rw [hj']
    cases s <;> rfl
  · show (bif b then (w' i).2 else (w' i).1) = bif b then (w i).2 else (w i).1
    by_cases hi : i = j
    · subst hi
      rw [hother b h, hj']
      cases b <;> cases s <;> first | rfl | exact absurd rfl h
    · rw [hrest i hi]
  · have hmem'' : (bif b then (w i).2 else (w i).1) = e ∨
        (bif b then (w i).2 else (w i).1) = M.succ e := hmem'
    have hi : i ≠ j := by
      rintro rfl
      rw [hother b h] at hmem''
      exact hmem''.elim hx hx'
    by_contra hcon
    have htip : if M.up e then i < j else j < i := by
      cases hu : M.up e
      · rw [hu] at hcon
        simp only [Bool.false_eq_true, if_false, not_lt] at hcon ⊢
        exact lt_of_le_of_ne hcon (Ne.symm hi)
      · rw [hu] at hcon
        simp only [if_true, not_lt] at hcon ⊢
        exact lt_of_le_of_ne hcon hi
    obtain ⟨h1, h2, h3, h4⟩ := hfree i htip
    cases b
    · exact hmem''.elim h1 h3
    · exact hmem''.elim h2 h4

omit hmem hnd in
/-- Moving one foot of a chord to an edge of the opposite direction reverses the sign of the
word. -/
private theorem wordSign_slide (w w' : Fin m → Fin M.c × Fin M.c)
    (e x : Fin M.c) (j : Fin m) (halt : M.up (M.succ e) = !M.up e)
    (hj : w j = (e, x) ∨ w j = (x, e))
    (hj' : w' j = (M.succ e, x) ∨ w' j = (x, M.succ e))
    (hrest : ∀ i, i ≠ j → w' i = w i) : wordSign M.up w' = -wordSign M.up w := by
  unfold wordSign
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ
      (fun i => (bif M.up (w i).1 then (1 : ℤ) else -1) * (bif M.up (w i).2 then 1 else -1))
      (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j,
        ((bif M.up (w' i).1 then (1 : ℤ) else -1) * (bif M.up (w' i).2 then 1 else -1)) =
      ∏ i ∈ Finset.univ.erase j,
        ((bif M.up (w i).1 then (1 : ℤ) else -1) * (bif M.up (w i).2 then 1 else -1)) :=
    Finset.prod_congr rfl fun i hi => by rw [hrest i (Finset.ne_of_mem_erase hi)]
  rw [h1, ← neg_mul]
  congr 1
  rcases hj with h | h <;> rcases hj' with h' | h' <;> rw [h, h'] <;> simp only [halt] <;>
    cases M.up e <;> cases M.up x <;> rfl

/-- **A foot slides over a critical point.**  Let the edge `e` and the next edge of its
component have opposite directions, so that they meet at a maximum or a minimum of the height,
and let the chord `j` of the word `w` join `e` to another edge `x`.  If no chord between the
chord `j` and the critical point (above `j` when `e` ascends, below `j` when it descends)
touches either of the two edges, then moving the foot of the chord `j` from `e` to the next edge
gives a word with the same chord diagram and the opposite sign. -/
theorem wordDiagram_slide_tip (w w' : Fin m → Fin M.c × Fin M.c)
    (e x : Fin M.c) (j : Fin m) (halt : M.up (M.succ e) = !M.up e)
    (hx : x ≠ e) (hx' : x ≠ M.succ e)
    (hj : w j = (e, x) ∨ w j = (x, e))
    (hj' : w' j = (M.succ e, x) ∨ w' j = (x, M.succ e))
    (hrest : ∀ i, i ≠ j → w' i = w i)
    (hfree : ∀ i, (if M.up e then i < j else j < i) →
      (w i).1 ≠ e ∧ (w i).2 ≠ e ∧ (w i).1 ≠ M.succ e ∧ (w i).2 ≠ M.succ e)
    (hw : ∀ i, (w i).1 ≠ (w i).2) :
    wordDiagram M.up M.comp M.rank w' = wordDiagram M.up M.comp M.rank w ∧
      wordSign M.up w' = -wordSign M.up w := by
  refine ⟨?_, wordSign_slide w w' e x j halt hj hj' hrest⟩
  have hne : ∀ i, (if M.up e then i < j else j < i) → i ≠ j := by
    intro i hi
    rintro rfl
    cases hu : M.up e <;> simp [hu] at hi
  have hswap : ∀ i, (if M.up e then i < j else j < i) →
      (Function.update w j ((w j).2, (w j).1) i).1 ≠ e ∧
      (Function.update w j ((w j).2, (w j).1) i).2 ≠ e ∧
      (Function.update w j ((w j).2, (w j).1) i).1 ≠ M.succ e ∧
      (Function.update w j ((w j).2, (w j).1) i).2 ≠ M.succ e := by
    intro i hi
    rw [Function.update_of_ne (hne i hi)]
    exact hfree i hi
  have hswap' : ∀ i, i ≠ j → w' i = Function.update w j ((w j).2, (w j).1) i := by
    intro i hi
    rw [Function.update_of_ne hi]
    exact hrest i hi
  rcases hj with h | h <;> rcases hj' with h' | h'
  · exact wordDiagram_slide_aligned hmem hnd w w' e x j false halt hx hx' h h' hrest hfree
  · rw [← wordDiagram_update_swap hmem w hw j]
    refine wordDiagram_slide_aligned hmem hnd _ w' e x j true halt hx hx' ?_ h' hswap' hswap
    rw [Function.update_self, h]
    rfl
  · rw [← wordDiagram_update_swap hmem w hw j]
    refine wordDiagram_slide_aligned hmem hnd _ w' e x j false halt hx hx' ?_ h' hswap' hswap
    rw [Function.update_self, h]
    rfl
  · exact wordDiagram_slide_aligned hmem hnd w w' e x j true halt hx hx' h h' hrest hfree

end Picture

end LinkInvariance

end Kontsevich
