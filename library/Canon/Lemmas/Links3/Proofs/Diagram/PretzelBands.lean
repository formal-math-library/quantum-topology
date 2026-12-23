import Canon.Lemmas.Diagram.CrossingChanges
import Canon.Lemmas.Knot.SliceRibbon.PretzelBandsDiagram

/-!
# Bands of crossings and pretzel diagrams

`Diagram.IsBandTangle` lists the arcs of a vertical band of crossings and `Diagram.IsThreeBands`
those of three such bands, closed up in a row.  The lists determine the diagrams: a band with a
crossing is the rational tangle of an integer, and three such bands are the pretzel diagram of three
integers.  For a band without crossings the list is empty, and leaves open which ends the two arcs
join.

## Main results

* `Published3.Links.PretzelBands.isBandTangle_iff`: bands with a crossing.
* `Published3.Links.PretzelBands.isBandTangle_zero_iff`: bands without crossings.
* `Published3.Links.PretzelBands.isThreeBands_iff`: three bands with crossings.
-/

open Diagram

namespace Published3.Links.PretzelBands

/-- If two pairings join `a` to `b`, they agree at both. -/
private theorem eq_and_eq {α : Type*} {e e' : α → α} (he : ∀ x, e (e x) = x)
    (he' : ∀ x, e' (e' x) = x) {a b : α} (h : e a = b) (h' : e' a = b) : e a = e' a ∧ e b = e' b :=
  ⟨h.trans h'.symm, by rw [← h, he, h, ← h', he']⟩

private theorem zmod_four_cases (i : ZMod 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  revert i; decide

/-- The arcs of a band of crossings determine it. -/
theorem isBandTangle_unique {T T' : TangleB.PD 2 2} {n : ℕ} {pos : Bool} (hn : 0 < n)
    (h : IsBandTangle T n pos) (h' : IsBandTangle T' n pos) : T = T' := by
  obtain ⟨N, e, e1, e2, ov, l, pl⟩ := T
  obtain ⟨N', e', e1', e2', ov', l', pl'⟩ := T'
  obtain rfl : N = n := h.numCrossings
  obtain rfl : N' = N := h'.numCrossings
  obtain rfl : l = 0 := h.loops
  obtain rfl : l' = 0 := h'.loops
  obtain rfl : ov = ov' := funext fun c => (h.oddOver c).trans (h'.oddOver c).symm
  have key : ∀ {a b}, e a = b → e' a = b → e a = e' a ∧ e b = e' b := fun h h' =>
    eq_and_eq e1 e1' h h'
  have top := fun (c : Fin N') (hc : c.val + 1 = N') =>
    And.intro (key (h.top c hc).1 (h'.top c hc).1) (key (h.top c hc).2 (h'.top c hc).2)
  have bottom := fun (c : Fin N') (hc : c.val = 0) =>
    And.intro (key (h.bottom c hc).1 (h'.bottom c hc).1) (key (h.bottom c hc).2 (h'.bottom c hc).2)
  have inner := fun (c c' : Fin N') (hc : c'.val = c.val + 1) =>
    And.intro (key (h.inner c c' hc).1 (h'.inner c c' hc).1)
      (key (h.inner c c' hc).2 (h'.inner c c' hc).2)
  obtain rfl : e = e' := by
    funext x
    rcases x with ⟨c, i⟩ | x
    · have h03 : e (.inl (c, 0)) = e' (.inl (c, 0)) ∧ e (.inl (c, 3)) = e' (.inl (c, 3)) := by
        by_cases hc : c.val + 1 = N'
        · exact ⟨(top c hc).1.1, (top c hc).2.1⟩
        · have := inner c ⟨c.val + 1, by omega⟩ rfl
          exact ⟨this.1.1, this.2.1⟩
      have h12 : e (.inl (c, 1)) = e' (.inl (c, 1)) ∧ e (.inl (c, 2)) = e' (.inl (c, 2)) := by
        by_cases hc : c.val = 0
        · exact ⟨(bottom c hc).1.1, (bottom c hc).2.1⟩
        · have := inner ⟨c.val - 1, by omega⟩ c (by simp only; omega)
          exact ⟨this.1.2, this.2.2⟩
      obtain rfl | rfl | rfl | rfl := zmod_four_cases i
      exacts [h03.1, h12.1, h12.2, h03.2]
    · have ht := top ⟨N' - 1, by omega⟩ (by simp only; omega)
      have hb := bottom ⟨0, hn⟩ rfl
      obtain rfl | rfl | rfl | rfl : x = endSW ∨ x = endSE ∨ x = endNW ∨ x = endNE := by
        revert x; decide
      exacts [hb.1.2, hb.2.2, ht.1.2, ht.2.2]
  rfl

/-- **Bands of crossings.** A tangle diagram is a vertical band of `|k|` crossings, `k ≠ 0`, with
the sign of `k`, exactly if it is the official rational tangle `1/k`. -/
theorem isBandTangle_iff {T : TangleB.PD 2 2} {k : ℤ} (hk : k ≠ 0) :
    IsBandTangle T k.natAbs (decide (0 < k)) ↔ T = rationalTangle [0, k] :=
  ⟨fun h => isBandTangle_unique (Int.natAbs_pos.2 hk) h (isBandTangle_rationalTangle hk), fun h =>
    h ▸ isBandTangle_rationalTangle hk⟩

/-- For a band without crossings any tangle diagram without crossings and circles will do. -/
theorem isBandTangle_zero_iff {T : TangleB.PD 2 2} {pos : Bool} :
    IsBandTangle T 0 pos ↔ T.numCrossings = 0 ∧ T.loops = 0 :=
  ⟨fun h => ⟨h.numCrossings, h.loops⟩, fun ⟨h, h'⟩ =>
    have c (c : Fin T.numCrossings) : False := absurd c.isLt (by omega)
    ⟨h, h', fun x => (c x).elim, fun x => (c x).elim, fun x => (c x).elim, fun x => (c x).elim⟩⟩

/-- The arcs of three bands of crossings in a row determine the diagram. -/
theorem isThreeBands_unique {D D' : PD} {n : Fin 3 → ℕ} {o : Fin 3 → Bool} (hn : ∀ i, 0 < n i)
    (h : IsThreeBands D n o) (h' : IsThreeBands D' n o) : D = D' := by
  obtain ⟨N, e, e1, e2, ov, ro, l⟩ := D
  obtain ⟨N', e', e1', e2', ov', ro', l'⟩ := D'
  obtain rfl : N = N' := h.numCrossings.trans h'.numCrossings.symm
  obtain rfl : l = 0 := h.loops
  obtain rfl : l' = 0 := h'.loops
  have key : ∀ {a b}, e a = b → e' a = b → e a = e' a ∧ e b = e' b := fun h h' =>
    eq_and_eq e1 e1' h h'
  have top := fun (i : Fin 3) (c c' : Fin N) (hc : c.val + 1 = bandStart n i + n i)
    (hc' : c'.val + 1 = bandStart n (i + 1) + n (i + 1)) =>
      key (h.top i c c' hc hc') (h'.top i c c' hc hc')
  have bottom := fun (i : Fin 3) (c c' : Fin N) (hc : c.val = bandStart n i)
    (hc' : c'.val = bandStart n (i + 1)) =>
      key (h.bottom i c c' hc hc') (h'.bottom i c c' hc hc')
  have inner := fun (i : Fin 3) (c c' : Fin N) (h1 : bandStart n i ≤ c.val)
    (h2 : c.val + 1 < bandStart n i + n i) (h3 : c'.val = c.val + 1) =>
      And.intro (key (h.inner i c c' h1 h2 h3).1 (h'.inner i c c' h1 h2 h3).1)
        (key (h.inner i c c' h1 h2 h3).2 (h'.inner i c c' h1 h2 h3).2)
  have hN : N = n 0 + n 1 + n 2 := h.numCrossings
  have band : ∀ c : Fin N, ∃ i, bandStart n i ≤ c.val ∧ c.val < bandStart n i + n i := fun c => by
    have hc := c.isLt
    by_cases h0 : c.val < n 0
    · exact ⟨0, by simp [bandStart, h0]⟩
    by_cases h1 : c.val < n 0 + n 1
    · exact ⟨1, by simp [bandStart]; omega⟩
    · exact ⟨2, by simp [bandStart]; omega⟩
  have le : ∀ i, bandStart n i + n i ≤ N := fun i => by
    fin_cases i <;> simp [bandStart] <;> omega
  have edge : ∀ x, e x = e' x := by
    rintro ⟨c, i⟩
    obtain ⟨b, hb, hb'⟩ := band c
    obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by simp⟩
    have h1 := hn a
    have h3 := hn (a + 1 + 1)
    have l1 := le a
    have l2 := le (a + 1)
    have l3 := le (a + 1 + 1)
    have h03 : e (c, 0) = e' (c, 0) ∧ e (c, 3) = e' (c, 3) := by
      by_cases hc : c.val + 1 < bandStart n (a + 1) + n (a + 1)
      · have i1 := inner (a + 1) c ⟨c + 1, by omega⟩ hb hc rfl
        exact ⟨i1.1.1, i1.2.1⟩
      · exact ⟨(top a ⟨bandStart n a + n a - 1, by omega⟩ c (by simp only; omega) (by omega)).2,
          (top (a + 1) c ⟨bandStart n (a + 1 + 1) + n (a + 1 + 1) - 1, by omega⟩ (by omega)
            (by simp only; omega)).1⟩
    have h12 : e (c, 1) = e' (c, 1) ∧ e (c, 2) = e' (c, 2) := by
      by_cases hc : c.val = bandStart n (a + 1)
      · exact ⟨(bottom a ⟨bandStart n a, by omega⟩ c rfl hc).2,
          (bottom (a + 1) c ⟨bandStart n (a + 1 + 1), by omega⟩ hc rfl).1⟩
      · have i1 := inner (a + 1) ⟨c - 1, by omega⟩ c (by simp only; omega) (by simp only; omega)
          (by simp only; omega)
        exact ⟨i1.1.2, i1.2.2⟩
    obtain rfl | rfl | rfl | rfl := zmod_four_cases i
    exacts [h03.1, h12.1, h12.2, h03.2]
  refine PD.ext' rfl (fun d => (edge d).symm) (fun d => ?_) rfl
  obtain ⟨i, hi, hi'⟩ := band d.1
  refine (PD.isOver_eq ⟨N, e', e1', e2', ov', ro', 0⟩ d.1 d.2).trans
    (Eq.trans ?_ (PD.isOver_eq ⟨N, e, e1, e2, ov, ro, 0⟩ d.1 d.2).symm)
  exact congrArg _ ((h'.oddOver i d.1 hi hi').trans (h.oddOver i d.1 hi hi').symm)

/-- **Pretzel diagrams.** A diagram consists of three vertical bands of `|k i|` crossings,
`k i ≠ 0`, with the signs of the `k i`, exactly if it is the official pretzel diagram
`P(k 0, k 1, k 2)`. -/
theorem isThreeBands_iff {D : PD} {k : Fin 3 → ℤ} (hk : ∀ i, k i ≠ 0) :
    IsThreeBands D (fun i => (k i).natAbs) (fun i => decide (0 < k i)) ↔
      D = pretzel [k 0, k 1, k 2] :=
  ⟨fun h => isThreeBands_unique (fun i => Int.natAbs_pos.2 (hk i)) h (isThreeBands_pretzel hk),
    fun h => h ▸ isThreeBands_pretzel hk⟩

end Published3.Links.PretzelBands
