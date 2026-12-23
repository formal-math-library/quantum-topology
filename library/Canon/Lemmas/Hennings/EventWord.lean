/-
The word of the events on a strand and the Hennings word of its passages.
-/
import Canon.Diagram.Sliced
import Canon.Hennings.Bead
import Canon.Lemmas.Diagram.SlicedLookup
import Canon.Lemmas.Hopf.EventWord

/-!
# The word of the events on a strand and the Hennings word of its passages

A strand of a sliced diagram is recorded in two ways.  The scan of the diagram lists its *events*:
every piece that the strand enters, with the kind of the piece and the end at which it is entered;
in a state sum every event stands for an element of the Hopf algebra (`Hopf.evLit`), a leg of the
R-matrix at a crossing and the pivotal element `G` or its inverse at an extremum run through from
left to right.  The rotational Gauss code lists only the *passages* through the crossings, each
with the number of half turns made by the tangent so far, and the Hennings algorithm replaces a
passage by a bead, the leg of the R-matrix moved by a power of the antipode (`Hennings.bead`).

This file compares the two products along a list of consecutive events, for the legs of the
state sum of the modules: at a `crossPos` the legs `s`, `t` of `R = ∑ s ⊗ t` on the overpassing
and on the underpassing strand, at a `crossNeg` the legs `S ∘ s`, `t` of its inverse.  In the
rules of Kauffman and Radford (`Hennings.bead`) these are the beads of the passages with over
and under exchanged, through crossings of the other sign.

## Main results

* `Diagram.Sliced.passagesAux_cons_of_isCross`, `Diagram.Sliced.passagesAux_cons_of_not_isCross`:
  the passages of a strand, one piece at a time.
* `Diagram.Sliced.turn_eq_sub`: the full turn made in a piece, from the numbers of half turns.
* `Hennings.evWord_mul_zpow`: the product of the elements of the events is the Hennings word of
  the passages, up to the powers of `G` fixed by the numbers of half turns at the two ends.
* `Hennings.sum_turn_eq`: the number of full turns along the events in terms of the numbers of
  half turns.
-/

namespace Diagram.Sliced

variable {w : List (List Elementary)} {g : ℕ × Bool × ℕ} {p : ℕ} {kind : Elementary} {loc : ℕ}

/-- A strand makes no half turn in a crossing. -/
theorem bend_eq_zero_of_isCross (hp : pieceAt w g = some (p, kind, loc))
    (hk : kind.isCross = true) : bend w g = 0 := by
  cases kind <;> simp_all [bend, Elementary.isCross]

/-- A piece that is not a crossing contributes no passage, only its half turn. -/
theorem passagesAux_cons_of_not_isCross (hp : pieceAt w g = some (p, kind, loc))
    (hk : kind.isCross = false) (gs : List (ℕ × Bool × ℕ)) (r : ℤ) :
    passagesAux w (g :: gs) r = passagesAux w gs (r + bend w g) := by
  cases kind <;> simp_all [passagesAux, Elementary.isCross]

/-- The passage contributed by a crossing: the strand entered at the end `loc` of the side
`g.2.1` passes over exactly when the crossing is a `crossPos` and the end is the bottom left or
the top right one, or the crossing is a `crossNeg` and the end is one of the two others. -/
theorem passagesAux_cons_of_isCross (hp : pieceAt w g = some (p, kind, loc))
    (hk : kind.isCross = true) (gs : List (ℕ × Bool × ℕ)) (r : ℤ) :
    passagesAux w (g :: gs) r =
      ((dartEnds w).idxOf g / 4,
        (g.2.1 == decide (loc = 1)) == decide (kind = Elementary.crossPos), r) ::
        passagesAux w gs r := by
  cases kind <;> simp_all [passagesAux, Elementary.isCross, Elementary.over]
  cases g.2.1 <;> cases decide (loc = 1) <;> rfl

/-- The parity of the number of half turns after a piece: a strand that has made `r` half turns
runs downwards exactly when `r` is odd, and it changes its vertical direction exactly in the
extrema. -/
theorem bne_decide_iff_add_bend (hp : pieceAt w g = some (p, kind, loc))
    (hl : loc < kind.ends g.2.1) {r : ℤ} (h0 : g.2.1 = true ↔ r % 2 = 1) :
    (g.2.1 != decide (kind = Elementary.max ∨ kind = Elementary.min)) = true ↔
      (r + bend w g) % 2 = 1 := by
  obtain ⟨row, top, place⟩ := g
  rcases loc with _ | _ | loc <;> cases kind <;> cases top <;>
    simp_all [bend, Elementary.ends] <;> omega

/-- The full turn made in a piece, from the numbers of half turns before and after it. -/
theorem turn_eq_sub (hp : pieceAt w g = some (p, kind, loc))
    (hl : loc < kind.ends g.2.1) {r : ℤ} (h0 : g.2.1 = true ↔ r % 2 = 1) :
    turn w g = (r + bend w g) / 2 - r / 2 := by
  obtain ⟨row, top, place⟩ := g
  rcases loc with _ | _ | loc <;> cases kind <;> cases top <;>
    simp_all [bend, turn, Elementary.ends] <;> omega

end Diagram.Sliced

namespace Hennings

open Diagram Diagram.Sliced

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- The word of a list of passages with one more passage in front. -/
private theorem word_cons' (G : Aˣ) {ι : Type*} (s t : ι → A) {M : ℕ} (neg : Fin M → Bool)
    (f : Fin M → ι) (p : Fin M × Bool × ℤ) (l : List (Fin M × Bool × ℤ)) :
    word k G s t neg f (p :: l) = word k G s t neg f l * bead k G s t neg f p := by
  simp [word]

/-- Moving the power of `G` that ends a bead to the other side of it. -/
theorem zpow_mul_antipodePow (G : Aˣ) (h : ℤ) (x : A) :
    (↑(G ^ (-(h / 2))) : A) * antipodePow k G h x =
      (if h % 2 = 0 then x else HopfAlgebra.antipode k x) * ↑(G ^ (-(h / 2))) := by
  rw [antipodePow, ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel,
    zpow_zero, Units.val_one, one_mul]

/-- The element of an event at a piece that is not a crossing is the power of `G` given by the
full turn made in the piece. -/
theorem evLit_eq_zpow_turn (w : List (List Elementary)) (G : Aˣ)
    (hG : HopfAlgebra.antipode k (G : A) = ↑G⁻¹) (aP bP aN bN : ℕ → A) (ev : Event) {p : ℕ}
    (hp : pieceAt w ev.1 = some (p, ev.2.1, ev.2.2.1)) (hk : ev.2.1.isCross = false)
    (hl : ev.2.2.1 < ev.2.1.ends ev.1.2.1) :
    Hopf.evLit k (G : A) aP bP aN bN ev = ↑(G ^ (-(turn w ev.1))) := by
  obtain ⟨⟨row, top, place⟩, kind, loc, num⟩ := ev
  rcases loc with _ | _ | loc <;> cases kind <;> cases top <;>
    simp_all [Hopf.evLit, turn, Elementary.ends, Elementary.isCross]

/-- The element of an event at a crossing is the bead of its passage with over and under
exchanged, through a crossing of the other sign, up to the power of `G` fixed by the number `r`
of half turns made so far. -/
theorem evLit_mul_zpow_of_isCross (G : Aˣ) {ι : Type*} (s t : ι → A) {M : ℕ}
    (neg : Fin M → Bool) (f : Fin M → ι) (ev : Event) (hk : ev.2.1.isCross = true)
    (hl : ev.2.2.1 < ev.2.1.ends ev.1.2.1) (hm : ev.2.2.2 < M)
    (hq : neg ⟨ev.2.2.2, hm⟩ = decide (ev.2.1 = Elementary.crossNeg)) {r : ℤ}
    (h0 : ev.1.2.1 = true ↔ r % 2 = 1) :
    Hopf.evLit k (G : A) (Hopf.legAt s f) (Hopf.legAt t f)
        (Hopf.legAt (fun j => HopfAlgebra.antipode k (s j)) f) (Hopf.legAt t f) ev *
        ↑(G ^ (-(r / 2))) =
      ↑(G ^ (-(r / 2))) * bead k G s t neg f (⟨ev.2.2.2, hm⟩,
        !((ev.1.2.1 == decide (ev.2.2.1 = 1)) == decide (ev.2.1 = Elementary.crossPos)), r) := by
  obtain ⟨⟨row, top, place⟩, kind, loc, num⟩ := ev
  rw [bead, zpow_mul_antipodePow]
  congr 1
  rcases loc with _ | _ | loc <;> cases kind <;> cases top <;>
    simp_all [Hopf.evLit, Hopf.legAt, Elementary.ends, Elementary.isCross]

/-- The events `evs` along a strand of the sliced word `w`, the first of them entered after `r₀`
half turns of the tangent: the product of their elements, with the legs `s` or `S ∘ s` of the
R-matrix on the overpassing strands and `t` on the underpassing ones, times `G ^ (-(r₀ / 2))`,
equals `G ^ (-(r / 2))` times the Hennings word of the passages of the strand through the
crossings, over and under exchanged and the signs of the crossings changed, where `r` is the
number of half turns made after the last event. -/
theorem evWord_mul_zpow (w : List (List Elementary)) (G : Aˣ)
    (hG : HopfAlgebra.antipode k (G : A) = ↑G⁻¹)
    {ι : Type*} (s t : ι → A) {M : ℕ} (neg : Fin M → Bool) (f : Fin M → ι)
    (evs : List Event) (r₀ : ℤ)
    (hpiece : ∀ ev ∈ evs, ∃ p, pieceAt w ev.1 = some (p, ev.2.1, ev.2.2.1))
    (hloc : ∀ ev ∈ evs, ev.2.2.1 < ev.2.1.ends ev.1.2.1)
    (hnum : ∀ ev ∈ evs, ev.2.1.isCross = true → ev.2.2.2 = (dartEnds w).idxOf ev.1 / 4)
    (hlt : ∀ ev ∈ evs, ev.2.1.isCross = true → ev.2.2.2 < M)
    (hneg : ∀ ev ∈ evs, ∀ h : ev.2.2.2 < M, ev.2.1.isCross = true →
      neg ⟨ev.2.2.2, h⟩ = decide (ev.2.1 = Elementary.crossNeg))
    (hchain : List.IsChain (fun ev ev' : Event =>
      ev'.1.2.1 = (ev.1.2.1 != decide (ev.2.1 = Elementary.max ∨ ev.2.1 = Elementary.min))) evs)
    (hhead : ∀ ev ∈ evs.head?, (ev.1.2.1 = true ↔ r₀ % 2 = 1)) :
    Hopf.evWord k (G : A) (Hopf.legAt s f) (Hopf.legAt t f)
        (Hopf.legAt (fun j => HopfAlgebra.antipode k (s j)) f) (Hopf.legAt t f) evs *
        ↑(G ^ (-(r₀ / 2))) =
      ↑(G ^ (-((r₀ + (evs.map fun ev => bend w ev.1).sum) / 2))) *
        word k G s t neg f ((passagesAux w (evs.map Prod.fst) r₀).filterMap fun p =>
          if h : p.1 < M then some (⟨p.1, h⟩, !p.2.1, p.2.2) else none) := by
  induction evs generalizing r₀ with
  | nil => simp [Hopf.evWord, word, passagesAux]
  | cons ev l ih =>
    have ih' := fun r' => ih r' (fun e he => hpiece e (List.mem_cons_of_mem _ he))
      (fun e he => hloc e (List.mem_cons_of_mem _ he))
      (fun e he => hnum e (List.mem_cons_of_mem _ he))
      (fun e he => hlt e (List.mem_cons_of_mem _ he))
      (fun e he => hneg e (List.mem_cons_of_mem _ he)) (List.isChain_cons.1 hchain).2
    obtain ⟨p, hp⟩ := hpiece ev List.mem_cons_self
    have hl := hloc ev List.mem_cons_self
    have h0 := hhead ev (by simp)
    have hnext : ∀ ev' ∈ l.head?, (ev'.1.2.1 = true ↔ (r₀ + bend w ev.1) % 2 = 1) := by
      intro ev' hev'
      rw [(List.isChain_cons.1 hchain).1 ev' hev']
      exact bne_decide_iff_add_bend hp hl h0
    rw [Hopf.evWord_cons, List.map_cons, List.map_cons, List.sum_cons, mul_assoc, ← add_assoc]
    cases hk : ev.2.1.isCross with
    | false =>
      rw [passagesAux_cons_of_not_isCross hp hk, ← ih' _ hnext,
        evLit_eq_zpow_turn w G hG _ _ _ _ ev hp hk hl, turn_eq_sub hp hl h0, ← Units.val_mul,
        ← zpow_add]
      congr 3
      ring
    | true =>
      have hm := hlt ev List.mem_cons_self hk
      have hb := bend_eq_zero_of_isCross hp hk
      rw [hb, add_zero] at hnext ⊢
      rw [evLit_mul_zpow_of_isCross G s t neg f ev hk hl hm (hneg ev List.mem_cons_self hm hk) h0,
        ← mul_assoc, ih' _ hnext, mul_assoc, passagesAux_cons_of_isCross hp hk,
        ← hnum ev List.mem_cons_self hk, List.filterMap_cons_some (dif_pos hm), word_cons']

/-- Along the events `evs` of a strand of the sliced word `w`, the first of them entered after
`r₀` half turns of the tangent, the number of full turns is the difference of the numbers of
half turns at the end and at the beginning, each halved and rounded down. -/
theorem sum_turn_eq (w : List (List Elementary)) (evs : List Event) (r₀ : ℤ)
    (hpiece : ∀ ev ∈ evs, ∃ p, pieceAt w ev.1 = some (p, ev.2.1, ev.2.2.1))
    (hloc : ∀ ev ∈ evs, ev.2.2.1 < ev.2.1.ends ev.1.2.1)
    (hchain : List.IsChain (fun ev ev' : Event =>
      ev'.1.2.1 = (ev.1.2.1 != decide (ev.2.1 = Elementary.max ∨ ev.2.1 = Elementary.min))) evs)
    (hhead : ∀ ev ∈ evs.head?, (ev.1.2.1 = true ↔ r₀ % 2 = 1)) :
    (evs.map fun ev => turn w ev.1).sum =
      (r₀ + (evs.map fun ev => bend w ev.1).sum) / 2 - r₀ / 2 := by
  induction evs generalizing r₀ with
  | nil => simp
  | cons ev l ih =>
    obtain ⟨p, hp⟩ := hpiece ev List.mem_cons_self
    have hl := hloc ev List.mem_cons_self
    have h0 := hhead ev (by simp)
    have hnext : ∀ ev' ∈ l.head?, (ev'.1.2.1 = true ↔ (r₀ + bend w ev.1) % 2 = 1) := by
      intro ev' hev'
      rw [(List.isChain_cons.1 hchain).1 ev' hev']
      exact bne_decide_iff_add_bend hp hl h0
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ← add_assoc,
      ih _ (fun e he => hpiece e (List.mem_cons_of_mem _ he))
        (fun e he => hloc e (List.mem_cons_of_mem _ he)) (List.isChain_cons.1 hchain).2 hnext,
      turn_eq_sub hp hl h0]
    ring

end Hennings
