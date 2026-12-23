/-
The levels of a parenthesised diagram laid down as the events of a sliced diagram.
-/
import Canon.Kontsevich.Combinatorial.Diagram
import Canon.Lemmas.Kontsevich.Combinatorial.BracketEvents
import Canon.Lemmas.StrandChord.SlicedPlat.Word

/-!
# From levels to events

A list of levels of a decomposed parenthesised diagram, with the directions of the strands on its
cuts, gives a list of events of a sliced diagram: the crossings, maxima and minima in their order,
a maximum or a minimum exchanged when its left edge is directed downwards.  The product of the
elements of the levels on the edges, the associators of the moves of brackets among them, agrees
under a closing map with the value of the events, the brackets of every cut being carried to the
left-normed ones.

* `Kontsevich.Level.Shape.events`, `Kontsevich.Level.Shape.Chained`, `Kontsevich.Level.Shape.numCaps`.
* `Kontsevich.Level.Shape.stepEl`, `Kontsevich.Level.Shape.steps`.
* `Kontsevich.Level.Shape.map_steps`, `Kontsevich.Level.Shape.comb_eventsWord_steps`.
-/

open StrandChord StrandChord.SlicedPlat StrandChord.MonomialCoherence
open CompletedChordAlgebra SemidirectProduct

namespace Kontsevich

namespace Level.Shape

/-- The row of a move of brackets. -/
theorem row_move (rev : Bool) (t : FreeMagma Unit) (i : ℕ) (A B C : FreeMagma Unit)
    {hi : i < t.length} :
    (move rev t i A B C (hi := hi)).row =
      List.replicate (move rev t i A B C (hi := hi)).width .id := rfl

/-- The event of a level, from the directions of the strands on the cuts above and below it. -/
def event : Level.Shape → List Bool → List Bool → List Event
  | .crossing pos _ i, _, _ => [.cross i pos]
  | .cap _ i, _, b => [.cap i (!b.getD i false)]
  | .cup _ i, t, _ => [.cup i (!t.getD i false)]
  | .move .., _, _ => []

/-- The events of a list of levels, from the directions of the strands on all cuts. -/
def events : List Level.Shape → List (List Bool) → List Event
  | [], _ => []
  | l :: ls, o => l.event o.headI o.tail.headI ++ events ls o.tail

/-- Consecutive levels share the brackets of their cut, the first cut carrying `w` and the last
one being empty. -/
def Chained : List Level.Shape → NonAssocWord Unit → Prop
  | [], w => w = 1
  | l :: ls, w => l.above = w ∧ Chained ls l.below

/-- The number of pairs of ended edges below a level, from that number above it. -/
def deadBelow : Level.Shape → ℕ → ℕ
  | .cup _ _, d => d + 1
  | _, d => d

/-- The number of maxima of a list of levels. -/
def numCaps : List Level.Shape → ℕ
  | [] => 0
  | .cap _ _ :: ls => numCaps ls + 1
  | _ :: ls => numCaps ls

/-- The permutation by which the edges on the cut below a level come from those above it. -/
noncomputable def stepPerm (N : ℕ) :
    Level.Shape → List Bool → List Bool → ℕ → Equiv.Perm (Fin N)
  | .crossing _ _ i, _, _, d => sw N (2 * d + i)
  | .cap t i, _, b, d =>
      flipPerm N (2 * d + (t.length - 1)) (!b.getD i false) *
        slidePerm N (2 * d + i) (t.length - 1 - i)
  | .cup _ i, t, _, d => slidePerm N (2 * d) i * flipPerm N (2 * d) (!t.getD i false)
  | .move .., _, _, _ => 1

variable {R : Type*} [CommRing R] [Algebra ℚ R] {Φ : CompletedChordAlgebra R (Fin 3)}
  (h : IsAssociator R Φ)

/-- The chords of a level on the places of the edges above it. -/
noncomputable def chordsEl (N : ℕ) : Level.Shape → ℕ → (CompletedChordAlgebra R (Fin N))ˣ
  | .crossing pos _ i, d => if pos then rPair N (2 * d + i) else (rPair N (2 * d + i))⁻¹
  | .move rev _ i A B C, d =>
      if rev then (assocAt h N (2 * d + i) A.length B.length C.length)⁻¹
      else assocAt h N (2 * d + i) A.length B.length C.length
  | _, _ => 1

/-- The element of a level on the edges. -/
noncomputable def stepEl (N : ℕ) (l : Level.Shape) (t b : List Bool) (d : ℕ) : Strands R N :=
  inl (l.chordsEl h N d) * inr (l.stepPerm N t b d)

/-- The product of the elements of a list of levels on the edges. -/
noncomputable def steps (N : ℕ) : List Level.Shape → List (List Bool) → ℕ → Strands R N
  | [], _, _ => 1
  | l :: ls, o, d => l.stepEl h N o.headI o.tail.headI d * steps N ls o.tail (l.deadBelow d)

/-- The number of points on the cut above a level. -/
theorem width_crossing (pos : Bool) (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    (crossing pos t i (hi := hi)).above.length = t.length + 1 ∧
      (crossing pos t i (hi := hi)).below.length = t.length + 1 := by
  have e := NonAssocWord.length_substAt Level.Shape.pair t i hi
  have hp : Level.Shape.pair.length = 2 := rfl
  exact ⟨by show (NonAssocWord.substAt Level.Shape.pair t i).length = _; omega,
    by show (NonAssocWord.substAt Level.Shape.pair t i).length = _; omega⟩

/-- The numbers of points on the cuts of a maximum. -/
theorem width_cap (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    (cap t i (hi := hi)).above.length + 1 = t.length ∧ (cap t i (hi := hi)).below.length =
        t.length + 1 := by
  have e := NonAssocWord.length_substAt Level.Shape.pair t i hi
  have e' := NonAssocWord.length_substAt (1 : NonAssocWord Unit) t i hi
  have hp : Level.Shape.pair.length = 2 := rfl
  rw [NonAssocWord.length_one] at e'
  exact ⟨by show (NonAssocWord.substAt 1 t i).length + 1 = _; omega,
    by show (NonAssocWord.substAt Level.Shape.pair t i).length = _; omega⟩

/-- The numbers of points on the cuts of a minimum. -/
theorem width_cup (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length) :
    (cup t i (hi := hi)).above.length = t.length + 1 ∧ (cup t i (hi := hi)).below.length + 1 =
        t.length :=
  ⟨(width_cap t i hi).2, (width_cap t i hi).1⟩

/-- The numbers of points on the cuts of a move of brackets. -/
theorem width_move (rev : Bool) (t : FreeMagma Unit) (i : ℕ) (A B C : FreeMagma Unit)
    (hi : i < t.length) :
    (move rev t i A B C (hi := hi)).above.length + 1 =
        t.length + (A.length + B.length + C.length) ∧
      (move rev t i A B C (hi := hi)).below.length + 1 =
          t.length + (A.length + B.length + C.length) := by
  have e := NonAssocWord.length_substAt (rightWord A B C) t i hi
  have e' := NonAssocWord.length_substAt (leftWord A B C) t i hi
  have hr : (rightWord A B C).length = A.length + (B.length + C.length) := rfl
  have hl : (leftWord A B C).length = A.length + B.length + C.length := rfl
  cases rev
  · exact ⟨by show (NonAssocWord.substAt (rightWord A B C) t i).length + 1 = _; omega,
      by show (NonAssocWord.substAt (leftWord A B C) t i).length + 1 = _; omega⟩
  · exact ⟨by show (NonAssocWord.substAt (leftWord A B C) t i).length + 1 = _; omega,
      by show (NonAssocWord.substAt (rightWord A B C) t i).length + 1 = _; omega⟩

/-- Chained levels give a valid list of events, with as many pairs as maxima. -/
theorem valid_events (ls : List Level.Shape) (o : List (List Bool)) (d : ℕ) (w : NonAssocWord Unit)
    (hc : Chained ls w) :
    w.length % 2 = 0 ∧ Valid (d + w.length / 2 + numCaps ls) (events ls o) d w.length := by
  induction ls generalizing o d w with
  | nil =>
    obtain rfl : w = 1 := hc
    simp [events, numCaps, Valid, NonAssocWord.length_one]
  | cons l ls ih =>
    obtain ⟨rfl, hc⟩ := hc
    cases l with
    | @crossing pos t i hp =>
      obtain ⟨e1, e2⟩ := width_crossing pos t i hp
      obtain ⟨h1, h2⟩ := ih o.tail d _ hc
      rw [e2] at h1 h2
      rw [e1]
      have hp' : i < t.length := hp
      exact ⟨h1, by omega, h2.facts.2, h2⟩
    | @cap t i hp =>
      obtain ⟨e1, e2⟩ := width_cap t i hp
      obtain ⟨h1, h2⟩ := ih o.tail d _ hc
      have hp' : i < t.length := hp
      have hf := h2.facts.2
      refine ⟨by omega, by omega, by simp only [numCaps]; omega, ?_⟩
      rw [show (cap t i (hi := hp)).above.length + 2 = (cap t i (hi := hp)).below.length by omega,
        show d + (cap t i (hi := hp)).above.length / 2 + numCaps (cap t i (hi := hp) :: ls) =
          d + (cap t i (hi := hp)).below.length / 2 + numCaps ls by simp only [numCaps]; omega]
      exact h2
    | @cup t i hp =>
      obtain ⟨e1, e2⟩ := width_cup t i hp
      obtain ⟨h1, h2⟩ := ih o.tail (d + 1) _ hc
      have hp' : i < t.length := hp
      have hf := h2.facts.2
      refine ⟨by omega, by omega, by simp only [numCaps]; omega, ?_⟩
      rw [show (cup t i (hi := hp)).above.length - 2 = (cup t i (hi := hp)).below.length by omega,
        show d + (cup t i (hi := hp)).above.length / 2 + numCaps (cup t i (hi := hp) :: ls) =
          d + 1 + (cup t i (hi := hp)).below.length / 2 + numCaps ls by simp only [numCaps]; omega]
      exact h2
    | @move rev t i A B C hp =>
      obtain ⟨e1, e2⟩ := width_move rev t i A B C hp
      obtain ⟨h1, h2⟩ := ih o.tail d _ hc
      rw [show (move rev t i A B C (hi := hp)).above.length =
          (move rev t i A B C (hi := hp)).below.length by omega]
      exact ⟨h1, h2⟩

variable {n : ℕ}

/-- The elements of levels and the value of their events have the same permutation. -/
theorem right_steps (ls : List Level.Shape) (o : List (List Bool)) (d : ℕ) (w : NonAssocWord Unit)
    (hc : Chained ls w) :
    (steps h (2 * n) ls o d).right =
      (eventsValue (2 * n) h (events ls o) d w.length).right := by
  induction ls generalizing o d w with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨rfl, hc⟩ := hc
    rw [steps, mul_right, ih o.tail _ _ hc]
    cases l with
    | @crossing pos t i hp =>
      obtain ⟨e1, e2⟩ := width_crossing pos t i hp
      show _ = (eventValue _ h (.cross i pos) d _ * eventsValue _ h _ d _).right
      rw [mul_right, right_eventValue, e1, e2]
      congr 1
      cases pos
      · simp only [stepEl, stepPerm, mul_right, right_inl, right_inr, one_mul, eventBraid,
          Bool.false_eq_true, if_false, map_inv, inv_right, right_braidRep_letterBraid]
        exact (sw_symm _).symm
      · simp only [stepEl, stepPerm, mul_right, right_inl, right_inr, one_mul, eventBraid,
          if_true, right_braidRep_letterBraid]
    | @cap t i hp =>
      obtain ⟨e1, e2⟩ := width_cap t i hp
      show _ = (eventValue _ h (.cap i _) d _ *
        eventsValue _ h (events ls o.tail) d ((cap t i (hi := hp)).above.length + 2)).right
      simp only [eventValue, stepEl, stepPerm, mul_right, right_inl, right_inr, one_mul, mul_one,
        deadBelow]
      rw [show (cap t i (hi := hp)).above.length + 2 = (cap t i (hi := hp)).below.length by omega,
        show (cap t i (hi := hp)).above.length = t.length - 1 by omega]
    | @cup t i hp =>
      obtain ⟨e1, e2⟩ := width_cup t i hp
      show _ = (eventValue _ h (.cup i _) d _ *
        eventsValue _ h (events ls o.tail) (d + 1) ((cup t i (hi := hp)).above.length - 2)).right
      simp only [eventValue, stepEl, stepPerm, mul_right, right_inl, right_inr, one_mul,
        deadBelow]
      rw [show (cup t i (hi := hp)).above.length - 2 = (cup t i (hi := hp)).below.length by omega]
    | @move rev t i A B C hp =>
      obtain ⟨e1, e2⟩ := width_move rev t i A B C hp
      show _ = (eventsValue _ h _ d _).right
      simp only [stepEl, stepPerm, mul_right, right_inl, right_inr, one_mul, deadBelow]
      rw [show (move rev t i A B C (hi := hp)).above.length =
          (move rev t i A B C (hi := hp)).below.length by omega]
      rfl

variable {V : Type*} [AddCommGroup V] [Module R V]
  {K : CompletedChordAlgebra R (Fin (2 * n)) →ₗ[R] V} {τ : Equiv.Perm (Fin (2 * n))}

/-- **The levels of a bracketed diagram agree with its events.** -/
theorem map_steps (hK : IsClosing K τ) (ls : List Level.Shape) :
    ∀ (o : List (List Bool)) (d : ℕ) (w : NonAssocWord Unit), Chained ls w →
      Valid n (events ls o) d w.length → ∀ G : Strands R (2 * n),
        G ∈ low R (2 * d + w.length) → (G * steps h (2 * n) ls o d).right = τ →
        K (G * steps h (2 * n) ls o d).left.val =
          K (G * (inl (combWord h (2 * n) (2 * d) w 0) *
            eventsValue (2 * n) h (events ls o) d w.length)).left.val := by
  induction ls with
  | nil =>
    intro o d w hc _ G _ _
    obtain rfl : w = 1 := hc
    simp [steps, events, eventsValue, combWord_one]
  | cons l ls ih =>
    intro o d w hc hv G hG hτ
    obtain ⟨rfl, hc⟩ := hc
    have hr := right_steps h (n := n) ls o.tail (l.deadBelow d) l.below hc
    rw [steps, ← mul_assoc] at hτ ⊢
    cases l with
    | @crossing pos t i hp =>
      obtain ⟨e1, e2⟩ := width_crossing pos t i hp
      obtain ⟨hv1, hv2, hv3⟩ := hv
      rw [e1] at hG hv1 hv2 hv3
      rw [← e2] at hv3
      have hp' : i < t.length := hp
      have hlow : (crossing pos t i (hi := hp)).stepEl h (2 * n) o.headI o.tail.headI d ∈
          low R (2 * d + (crossing pos t i (hi := hp)).below.length) := by
        refine Subgroup.mul_mem _ ?_ (inr_mem_low fun c hc => sw_fix _ (by omega) (by omega))
        have hR : (inl (rPair (2 * n) (2 * d + i)) : Strands R (2 * n)) ∈
            low R (2 * d + (crossing pos t i (hi := hp)).below.length) :=
          inl_pullU_mem_low _ (fun c hc => by
            unfold BraidRep.pair
            rw [if_neg (by omega), if_neg (by omega)]) _
        cases pos
        · simp only [chordsEl, Bool.false_eq_true, if_false, map_inv]
          exact Subgroup.inv_mem _ hR
        · exact hR
      show K (G * _ * steps h (2 * n) ls o.tail d).left.val = _
      rw [ih o.tail d _ hc hv3 _ (Subgroup.mul_mem _ (low_mono (by omega) hG) hlow) hτ]
      have hX : (crossing pos t i (hi := hp)).stepEl h (2 * n) o.headI o.tail.headI d =
          crossingEl (2 * d + i) pos := rfl
      have hev : inl (combWord h (2 * n) (2 * d) (crossing pos t i (hi := hp)).above 0) *
          eventsValue (2 * n) h (events (crossing pos t i (hi := hp) :: ls) o) d (crossing pos t
              i (hi := hp)).above.length =
          inl (combWord h (2 * n) (2 * d) (crossing pos t i (hi := hp)).above 0) *
            eventValue (2 * n) h (.cross i pos) d (crossing pos t i (hi := hp)).above.length *
            eventsValue (2 * n) h (events ls o.tail) d (crossing pos t
                i (hi := hp)).below.length := by
        rw [mul_assoc, show (crossing pos t i (hi := hp)).below.length = (crossing pos t
            i (hi := hp)).above.length by
          omega]
        rfl
      rw [hev, hX]
      show _ = K (G * (inl (combWord h (2 * n) (2 * d) (NonAssocWord.substAt
        (NonAssocWord.of () * NonAssocWord.of ()) t i) 0) * _ * _)).left.val
      rw [← crossing_mul_combWord h i pos d _ t hp' (by omega)]
      simp only [mul_assoc]
      rfl
    | @cap t i hp =>
      obtain ⟨e1, e2⟩ := width_cap t i hp
      obtain ⟨hv1, hv2, hv3⟩ := hv
      rw [show (cap t i (hi := hp)).above.length + 2 = (cap t i (hi := hp)).below.length by omega
          ] at hv3
      have hm := hv3.facts.1
      have hp' : i < t.length := hp
      have hX : (cap t i (hi := hp)).stepEl h (2 * n) o.headI o.tail.headI d =
          inr (flipPerm (2 * n) (2 * d + (cap t i (hi := hp)).above.length
              ) (!o.tail.headI.getD i false) *
            slidePerm (2 * n) (2 * d + i) ((cap t i (hi := hp)).above.length - i)) := by
        rw [show (cap t i (hi := hp)).above.length = t.length - 1 by omega]
        simp only [stepEl, chordsEl, map_one, one_mul, stepPerm]
      have hlow : (cap t i (hi := hp)).stepEl h (2 * n) o.headI o.tail.headI d ∈
          low R (2 * d + (cap t i (hi := hp)).below.length) := by
        rw [hX]
        refine inr_mem_low fun c hc => ?_
        rw [Equiv.Perm.mul_apply, slidePerm_fix _ _ (Or.inr (by omega)),
          flipPerm_fix _ _ (by omega) (by omega)]
      show K (G * _ * steps h (2 * n) ls o.tail d).left.val = _
      rw [ih o.tail d _ hc hv3 _ (Subgroup.mul_mem _ (low_mono (by omega) hG) hlow) hτ,
        hX, ← mul_assoc (G * inr _)]
      refine (hK.map_cap_combWord h (!o.tail.headI.getD i false) t (m := (cap t
          i (hi := hp)).above.length)
        (by omega) hp' (by omega) (by omega) hG).trans ?_
      rw [show (cap t i (hi := hp)).below.length = (cap t i (hi := hp)).above.length + 2 by omega,
          mul_assoc G,
        mul_assoc G, mul_assoc (inl _)]
      rfl
    | @cup t i hp =>
      obtain ⟨e1, e2⟩ := width_cup t i hp
      obtain ⟨hv1, hv2, hv3⟩ := hv
      rw [show (cup t i (hi := hp)).above.length - 2 = (cup t i (hi := hp)).below.length by omega
          ] at hv3
      have hp' : i < t.length := hp
      have hX : (cup t i (hi := hp)).stepEl h (2 * n) o.headI o.tail.headI d =
          inr (slidePerm (2 * n) (2 * d) i * flipPerm (2 * n) (2 * d) (!o.headI.getD i false)) := by
        simp only [stepEl, chordsEl, map_one, one_mul, stepPerm]
      have hlow : (cup t i (hi := hp)).stepEl h (2 * n) o.headI o.tail.headI d ∈
          low R (2 * (d + 1) + (cup t i (hi := hp)).below.length) := by
        rw [hX]
        refine inr_mem_low fun c hc => ?_
        rw [Equiv.Perm.mul_apply, flipPerm_fix _ _ (by omega) (by omega),
          slidePerm_fix _ _ (Or.inr (by omega))]
      show K (G * _ * steps h (2 * n) ls o.tail (d + 1)).left.val = _
      rw [ih o.tail (d + 1) _ hc hv3 _ (Subgroup.mul_mem _ (low_mono (by omega) hG) hlow) hτ,
        hX, ← mul_assoc (G * inr _)]
      refine (hK.map_cup_combWord h (!o.headI.getD i false) t (m := (cup t
          i (hi := hp)).above.length)
        (by omega) hp' (by omega) (eventsValue_mem_above h (events ls o.tail) (d + 1) _) ?_).trans
            ?_
      · rw [← hτ, hX, mul_right, mul_right (G * inr _) (steps _ _ _ _ _)]
        exact congrArg _ hr.symm
      rw [show (cup t i (hi := hp)).below.length = (cup t i (hi := hp)).above.length - 2 by omega,
          mul_assoc G,
        mul_assoc G, mul_assoc (inl _)]
      rfl
    | @move rev t i A B C hp =>
      obtain ⟨e1, e2⟩ := width_move rev t i A B C hp
      have hp' : i < t.length := hp
      have hw : (move rev t i A B C (hi := hp)).below.length =
          (move rev t i A B C (hi := hp)).above.length := by omega
      have hv' : Valid n (events ls o.tail) d (move rev t i A B C (hi := hp)).below.length := by
        rw [hw]
        exact hv
      have hfit := hv'.facts.2
      have hX : (move rev t i A B C (hi := hp)).stepEl h (2 * n) o.headI o.tail.headI d =
          inl ((move rev t i A B C (hi := hp)).chordsEl h (2 * n) d) := by
        simp only [stepEl, stepPerm, map_one, mul_one]
      have hlow : (move rev t i A B C (hi := hp)).stepEl h (2 * n) o.headI o.tail.headI d ∈
          low R (2 * d + (move rev t i A B C (hi := hp)).below.length) := by
        rw [hX]
        have hA : (inl (assocAt h (2 * n) (2 * d + i) A.length B.length C.length) :
            Strands R (2 * n)) ∈ low R (2 * d + (move rev t i A B C (hi := hp)).below.length) :=
          inl_pullU_mem_low _ (fun c hc => by
            unfold cable
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]) _
        cases rev
        · exact hA
        · simp only [chordsEl, if_true, map_inv]
          exact Subgroup.inv_mem _ hA
      have key : (move rev t i A B C (hi := hp)).chordsEl h (2 * n) d *
          combWord h (2 * n) (2 * d) (move rev t i A B C (hi := hp)).below 0 =
            combWord h (2 * n) (2 * d) (move rev t i A B C (hi := hp)).above 0 := by
        have e := combWord_substAt_move h (N := 2 * n) (2 * d) t i A B C hp' (by omega)
        cases rev
        · exact e.symm
        · simp only [chordsEl, if_true]
          rw [inv_mul_eq_iff_eq_mul]
          exact e
      show K (G * _ * steps h (2 * n) ls o.tail d).left.val = _
      rw [ih o.tail d _ hc hv' _ (Subgroup.mul_mem _ (low_mono (by omega) hG) hlow) hτ, hX,
        mul_assoc G, ← mul_assoc (inl _) (inl _), ← map_mul, key, hw]
      rfl

/-- **The plat closure of a bracketed diagram.** -/
theorem comb_eventsWord_steps {k : ℕ} (ls : List Level.Shape) (o : List (List Bool))
    (hc : Chained ls 1) (f : Fin k → Fin (numCaps ls)) :
    Plat.comb h (eventsWord (2 * numCaps ls) (events ls o) 0 0) f =
      Plat.kappaC R (steps h (2 * numCaps ls) ls o 0).right f
        (steps h (2 * numCaps ls) ls o 0).left.val := by
  have hv : Valid (numCaps ls) (events ls o) 0 0 := by
    have := (valid_events ls o 0 1 hc).2
    simpa [NonAssocWord.length_one] using this
  have hr := right_steps h (n := numCaps ls) ls o 0 1 hc
  rw [NonAssocWord.length_one] at hr
  rw [comb_eventsWord h _ hv f, ← hr]
  have := map_steps h (Plat.isClosing_kappaC (R := R) (steps h (2 * numCaps ls) ls o 0).right f)
    ls o 0 1 hc (by rw [NonAssocWord.length_one]; exact hv) 1 (Subgroup.one_mem _) (by rw [one_mul])
  rw [one_mul, one_mul, combWord_one, map_one, one_mul, NonAssocWord.length_one] at this
  exact this.symm

end Level.Shape

end Kontsevich
