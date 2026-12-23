/-
The Hennings bracket of the closure of a bottom tangle through the events along its components.
-/
import Canon.Lemmas.Hennings.EventWord
import Canon.Lemmas.Hennings.SlicedSum
import Canon.Lemmas.Diagram.SlicedChain

/-!
# The Hennings bracket of the closure of a bottom tangle

The closure of a sliced diagram `T` of a bottom tangle with `m` components is `T` with a row of
`m` minima below it.  When the `j`-th component of the closure, followed from the bottom end
`2 j + 1` of `T`, runs through the events `path j` and then through the `j`-th closing minimum,
its word in the Hennings algorithm, in the form of Kauffman and Radford for the diagram with all
crossings switched, is the word of the events `path j`; the word of `Hennings.closureBracket.sum` is
the antipode of it.

## Main results

* `Diagram.Sliced.passagesAux_append`: the passages along a strand cut in two parts.
* `Hennings.evWord_eq_zpow_mul_word`: the word of the events along a strand that starts upwards
  is the word of Kauffman and Radford (`Hennings.word`) for its passages with over and under
  exchanged, times the power of `G` given by its full turns.
* `Hennings.closureBracket.sum_closure_eq`: the Hennings sum of the closure as a sum over the
  indices of the crossings of the products of the values of the form, composed with the antipode, at
  the words of the events.
-/

namespace Diagram.Sliced

/-- The passages along the entrances of a strand cut in two parts: those of the first part,
followed by those of the second part, which starts with the half turns made in the first. -/
theorem passagesAux_append (w : List (List Elementary)) (l₁ l₂ : List (ℕ × Bool × ℕ)) (r : ℤ) :
    passagesAux w (l₁ ++ l₂) r =
      passagesAux w l₁ r ++ passagesAux w l₂ (r + (l₁.map (bend w)).sum) := by
  induction l₁ generalizing r with
  | nil => simp [passagesAux]
  | cons g l ih =>
    rw [List.cons_append, List.map_cons, List.sum_cons, ← add_assoc]
    rcases h : pieceAt w g with _ | ⟨p, kind, a⟩
    · have e : ∀ (gs : List (ℕ × Bool × ℕ)) (r : ℤ),
          passagesAux w (g :: gs) r = passagesAux w gs (r + bend w g) := by
        intro gs r
        simp [passagesAux, h]
      rw [e, e, ih]
    · cases hk : kind.isCross
      · rw [passagesAux_cons_of_not_isCross h hk, passagesAux_cons_of_not_isCross h hk, ih]
      · rw [passagesAux_cons_of_isCross h hk, passagesAux_cons_of_isCross h hk, ih,
          bend_eq_zero_of_isCross h hk, add_zero, List.cons_append]

variable {w : List (List Elementary)} {ev : Event}

/-- The entrance of an event at a piece of the word is an end of that piece. -/
private theorem EventAt.exists_pieceAt (h : EventAt w ev) :
    ∃ p, pieceAt w ev.1 = some (p, ev.2.1, ev.2.2.1) := by
  obtain ⟨⟨row, side, place⟩, kind, loc, num⟩ := ev
  obtain ⟨s₁, s₂, hrow, hplace, hloc, -⟩ := h
  simp only at hrow hplace hloc ⊢
  subst hplace
  exact ⟨s₁.length, pieceAt_eq w row s₁ s₂ kind hrow side loc hloc⟩

/-- The entrance of an event at a crossing is one of the ends of the crossings. -/
private theorem EventAt.mem_dartEnds (h : EventAt w ev) (hk : ev.2.1.isCross = true) :
    ev.1 ∈ dartEnds w := by
  obtain ⟨⟨row, side, place⟩, kind, loc, num⟩ := ev
  obtain ⟨s₁, s₂, hrow, hplace, hloc, -⟩ := h
  simp only at hrow hplace hloc hk ⊢
  subst hplace
  obtain ⟨L₁, L₂, hd, -, -⟩ := exists_dartEnds_eq w row s₁ s₂ kind hrow hk
  rw [hd]
  exact List.mem_append_right _ (List.mem_append_left _
    (mem_pieceEnds.mpr ⟨side, loc, hloc, rfl⟩))

/-- The number carried by an event at a crossing is the number of the crossing in the list of
the ends of the crossings. -/
private theorem EventAt.num_eq (h : EventAt w ev) (hk : ev.2.1.isCross = true) :
    ev.2.2.2 = (dartEnds w).idxOf ev.1 / 4 := by
  obtain ⟨⟨row, side, place⟩, kind, loc, num⟩ := ev
  obtain ⟨s₁, s₂, hrow, hplace, hloc, hnum⟩ := h
  simp only at hrow hplace hloc hnum hk ⊢
  subst hplace
  have hloc2 : loc < 2 := by
    cases kind <;> cases side <;> simp_all [Elementary.ends, Elementary.isCross]
  rw [hnum hk, idxOf_dartEnds_div_four w row s₁ s₂ kind hrow hk side loc hloc2]

/-- The number carried by an event at a crossing is smaller than the number of crossings. -/
private theorem EventAt.num_lt (h : EventAt w ev) (hk : ev.2.1.isCross = true) :
    ev.2.2.2 < (dartEnds w).length / 4 := by
  rw [h.num_eq hk]
  have h1 := List.idxOf_lt_length_of_mem (h.mem_dartEnds hk)
  have h2 := length_dartEnds w
  omega

/-- The first end of the block of the crossing of an event tells whether the crossing is a
`crossNeg`. -/
private theorem EventAt.isNegEnd (h : EventAt w ev) (hk : ev.2.1.isCross = true) :
    isNegEnd w ((dartEnds w).getD (4 * ev.2.2.2) (0, false, 0)) =
      decide (ev.2.1 = Elementary.crossNeg) := by
  obtain ⟨⟨row, side, place⟩, kind, loc, num⟩ := ev
  obtain ⟨s₁, s₂, hrow, hplace, hloc, hnum⟩ := h
  simp only at hrow hplace hloc hnum hk ⊢
  rw [hnum hk, isNegEnd_getD_dartEnds w row s₁ s₂ kind hrow hk]

/-- After an event the strand enters the next piece from the same side, except after a maximum
or a minimum, where the side changes. -/
private theorem EventAt.next_side (h : EventAt w ev) :
    (next w ev.1).2.1 =
      (ev.1.2.1 != decide (ev.2.1 = Elementary.max ∨ ev.2.1 = Elementary.min)) := by
  obtain ⟨⟨row, side, place⟩, kind, loc, num⟩ := ev
  obtain ⟨s₁, s₂, hrow, hplace, hloc, -⟩ := h
  simp only at hrow hplace hloc ⊢
  subst hplace
  rw [next, exit_eq w row s₁ s₂ kind hrow side loc hloc, cross]
  cases kind <;> cases side <;> simp [Elementary.through]

/-- Along consecutive events of a strand the sides of the entrances change exactly after the
maxima and the minima. -/
private theorem isChain_side_of_isChain_next (evs : List Event) (hev : ∀ ev ∈ evs, EventAt w ev)
    (hchain : List.IsChain (fun ev ev' : Event => next w ev.1 = ev'.1) evs) :
    List.IsChain (fun ev ev' : Event =>
      ev'.1.2.1 = (ev.1.2.1 != decide (ev.2.1 = Elementary.max ∨ ev.2.1 = Elementary.min)))
      evs := by
  induction evs with
  | nil => exact List.IsChain.nil
  | cons ev l ih =>
    refine List.isChain_cons.2 ⟨fun ev' hev' => ?_,
      ih (fun e he => hev e (List.mem_cons_of_mem _ he)) (List.isChain_cons.1 hchain).2⟩
    rw [← (List.isChain_cons.1 hchain).1 ev' hev']
    exact (hev ev List.mem_cons_self).next_side

end Diagram.Sliced

namespace Hennings

open Diagram Diagram.Sliced

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The events `evs` along a strand of the sliced word `w` whose first entrance is a lower end:
the product of their elements, with the legs of the R-matrix at the crossings, is the word of
Kauffman and Radford (`Hennings.word`) for the passages of the strand through the crossings,
with over and under exchanged and the signs of the crossings changed, times the power of `G`
given by the number of full turns of the strand. -/
theorem evWord_eq_zpow_mul_word (w : List (List Elementary)) (G : Aˣ)
    (hG : HopfAlgebra.antipode k (G : A) = ↑G⁻¹) {ι : Type*} (s t : ι → A)
    (f : Fin ((dartEnds w).length / 4) → ι) (evs : List Event)
    (hev : ∀ ev ∈ evs, EventAt w ev)
    (hchain : List.IsChain (fun ev ev' : Event => next w ev.1 = ev'.1) evs)
    (hhead : ∀ ev ∈ evs.head?, ev.1.2.1 = false) :
    Hopf.evWord k (G : A) (Hopf.legAt s f) (Hopf.legAt t f)
        (Hopf.legAt (fun j => HopfAlgebra.antipode k (s j)) f) (Hopf.legAt t f) evs =
      ↑(G ^ (-(evs.map fun ev => turn w ev.1).sum)) *
        word k G s t
          (fun c : Fin ((dartEnds w).length / 4) =>
            isNegEnd w ((dartEnds w).getD (4 * c.val) (0, false, 0))) f
          ((passagesAux w (evs.map Prod.fst) 0).filterMap fun p =>
            if h : p.1 < (dartEnds w).length / 4 then some (⟨p.1, h⟩, !p.2.1, p.2.2)
            else none) := by
  have hpiece : ∀ ev ∈ evs, ∃ p, pieceAt w ev.1 = some (p, ev.2.1, ev.2.2.1) :=
    fun ev h => (hev ev h).exists_pieceAt
  have hloc : ∀ ev ∈ evs, ev.2.2.1 < ev.2.1.ends ev.1.2.1 := by
    intro ev h
    obtain ⟨s₁, s₂, -, -, hl, -⟩ := hev ev h
    exact hl
  have hside := isChain_side_of_isChain_next evs hev hchain
  have hhead' : ∀ ev ∈ evs.head?, (ev.1.2.1 = true ↔ (0 : ℤ) % 2 = 1) := by
    intro ev h
    rw [hhead ev h]
    simp
  have key := evWord_mul_zpow w G hG s t
    (fun c : Fin ((dartEnds w).length / 4) =>
      isNegEnd w ((dartEnds w).getD (4 * c.val) (0, false, 0))) f evs 0 hpiece hloc
    (fun ev h hk => (hev ev h).num_eq hk) (fun ev h hk => (hev ev h).num_lt hk)
    (fun ev h _ hk => (hev ev h).isNegEnd hk) hside hhead'
  have hturn := sum_turn_eq w evs 0 hpiece hloc hside hhead'
  rw [Int.zero_ediv, neg_zero, zpow_zero, Units.val_one, mul_one] at key
  rw [Int.zero_ediv, sub_zero] at hturn
  rw [hturn, key]

/-- A product over the places of the list of the values of a function at `0, …, m - 1` is the
product over these numbers. -/
private theorem prod_get_map_range {α β : Type*} [CommMonoid β] (m : ℕ) (g : ℕ → α) (Φ : α → β) :
    ∏ i : Fin ((List.range m).map g).length, Φ (((List.range m).map g).get i) =
      ∏ j : Fin m, Φ (g j) := by
  refine Fintype.prod_equiv (finCongr (by simp)) _ _ fun i => ?_
  simp

/-- The row of `m` minima, cut at its `j`-th piece. -/
private theorem closure_getElem? (T : List (List Elementary)) (m j : ℕ) (hj : j < m) :
    (closure T m)[T.length]? = some (List.replicate j Elementary.min ++
      Elementary.min :: List.replicate (m - j - 1) Elementary.min) := by
  have h : List.replicate m Elementary.min = List.replicate j Elementary.min ++
      Elementary.min :: List.replicate (m - j - 1) Elementary.min := by
    rw [← List.replicate_succ, ← List.replicate_add]
    congr 1
    omega
  rw [← h]
  simp [closure]

/-- The left upper end of the `j`-th closing minimum of the closure. -/
private theorem pieceAt_closure (T : List (List Elementary)) (m j : ℕ) (hj : j < m) :
    pieceAt (closure T m) (T.length, true, 2 * j) = some (j, Elementary.min, 0) := by
  have h := pieceAt_eq (closure T m) T.length _ _ Elementary.min (closure_getElem? T m j hj)
    true 0 (by simp [Elementary.ends])
  have h2 : simpleEnds (List.replicate j Elementary.min) true = 2 * j := by
    simp [simpleEnds, Elementary.ends, mul_comm]
  rw [h2, List.length_replicate, add_zero] at h
  exact h

/-- **The Hennings sum of the closure of a bottom tangle.**  If, for every `j < m`, the orbit
of the closure of `T` from the bottom end `2 j + 1` consists of the entrances of the events
`path j` followed by the closing minimum, then, for a pivotal element `G`, the sum of the
products of the beads of the closure, read from the bottom ends `2 j + 1`, is the sum over the
indices of the crossings of the products of the values of `lam ∘ S` at the words of the
events. -/
theorem closureBracket.sum_closure_eq (T : List (List Elementary)) (m : ℕ)
    (path : Fin m → List Event) (M : ℕ) (hM : (dartEnds (closure T m)).length = 4 * M)
    (hpath : ∀ j : Fin m,
      orbit (closure T m) (T.length - 1, false, 2 * j.val + 1) =
        (path j).map Prod.fst ++ [(T.length, true, 2 * j.val)] ∧
      (∃ ev, (path j).head? = some ev ∧ ev.1 = (T.length - 1, false, 2 * j.val + 1)) ∧
      List.IsChain (fun ev ev' : Event => next (closure T m) ev.1 = ev'.1) (path j) ∧
      ∀ ev ∈ path j, EventAt (closure T m) ev)
    (lam : A →ₗ[k] k) (G : Aˣ) (hG : Hopf.IsPivotalElem k (G : A))
    {ι : Type*} [Fintype ι] (s t : ι → A) :
    closureBracket.sum lam G s t (closure T m)
        ((List.range m).map fun j => (T.length - 1, false, 2 * j + 1)) =
      ∑ f : Fin M → ι, ∏ j : Fin m,
        (lam ∘ₗ HopfAlgebra.antipode k)
          (Hopf.evWord k (G : A) (Hopf.legAt s f) (Hopf.legAt t f)
            (Hopf.legAt (fun j => HopfAlgebra.antipode k (s j)) f) (Hopf.legAt t f)
            (path j)) := by
  obtain rfl : M = (dartEnds (closure T m)).length / 4 := by omega
  have hGS : HopfAlgebra.antipode k (G : A) = ↑G⁻¹ := by
    rw [← mul_one (HopfAlgebra.antipode k (G : A)), ← Units.mul_inv G, ← mul_assoc,
      hG.antipode_mul_cancel, one_mul]
  rw [closureBracket.sum_eq_bracket s t (closure T m) lam hG]
  unfold bracket
  refine Finset.sum_congr rfl fun f _ => ?_
  refine (prod_get_map_range m (fun j => (T.length - 1, false, 2 * j + 1))
    (fun x => (lam ∘ₗ HopfAlgebra.antipode k) (↑(G ^ (1 - whitneyDegree (closure T m) x)) *
      word k G s t
        (fun c : Fin ((dartEnds (closure T m)).length / 4) =>
          isNegEnd (closure T m) ((dartEnds (closure T m)).getD (4 * c.val) (0, false, 0))) f
        ((passages (closure T m) x).filterMap fun p =>
          if h : p.1 < (dartEnds (closure T m)).length / 4 then some (⟨p.1, h⟩, !p.2.1, p.2.2)
          else none)))).trans ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  obtain ⟨horb, ⟨ev₀, hev₀, hg₀⟩, hchain, hev⟩ := hpath j
  have hp := pieceAt_closure T m j.val j.isLt
  have hpass : passages (closure T m) (T.length - 1, false, 2 * j.val + 1) =
      passagesAux (closure T m) ((path j).map Prod.fst) 0 := by
    rw [passages, horb, passagesAux_append,
      passagesAux_cons_of_not_isCross hp (by simp [Elementary.isCross])]
    simp [passagesAux]
  have hW : whitneyDegree (closure T m) (T.length - 1, false, 2 * j.val + 1) =
      ((path j).map fun ev => turn (closure T m) ev.1).sum + 1 := by
    rw [whitneyDegree, horb, List.map_append, List.sum_append, List.map_map]
    simp [turn, hp, Function.comp_def]
  have hhead : ∀ ev ∈ (path j).head?, ev.1.2.1 = false := by
    intro ev h
    rw [hev₀] at h
    obtain rfl : ev₀ = ev := by simpa using h
    rw [hg₀]
  have hexp : 1 - (((path j).map fun ev => turn (closure T m) ev.1).sum + 1) =
      -((path j).map fun ev => turn (closure T m) ev.1).sum := by
    ring
  rw [hpass, hW, hexp, evWord_eq_zpow_mul_word (closure T m) G hGS s t f (path j) hev hchain hhead]

end Hennings
