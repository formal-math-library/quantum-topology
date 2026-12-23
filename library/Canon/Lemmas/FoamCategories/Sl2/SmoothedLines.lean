/-
The bits on the lines of a smoothed sliced link diagram are the functions on its circles.
-/
import Canon.Lemmas.FoamCategories.Sl2.SmoothedWord

/-!
# Bits on the lines of a smoothed word

A list of bits for every line of a sliced link diagram, with equal bits at the two ends of a
strand that crosses a row and different bits at the two ends of a strand that turns back, the
crossings being smoothed, amounts to a bit for each circle.

## Main definitions

* `FoamCat.RowFlips`, `FoamCat.IsSmoothColouring`: the lists of bits.
* `FoamCat.circleEquiv`: the bijection with the functions on the circles.

## Main results

* `FoamCat.IsArcAt.exists_endBit_eq`: every bit is that of the circle of its arc, up to a change
  that does not depend on the bits.
-/

namespace FoamCat

open Diagram Sliced Function

/-- The value at an end of a piece of the bits on the lines above and below it. -/
def pieceBit (top bot : List Bool) (x : Bool × ℕ) : Bool :=
  xor x.1 ((if x.1 then top else bot).getD x.2 false)

/-- Bits above and below a piece that alternate along it after smoothing. -/
def PieceFlips (t : Bool) (e : Elementary) (top bot : List Bool) : Prop :=
  top.length = e.ends true ∧ bot.length = e.ends false ∧ ∀ side, ∀ loc < e.ends side,
    pieceBit top bot (smoothThrough t e (side, loc)) = !pieceBit top bot (side, loc)

/-- Whether bits alternate along a piece is decidable. -/
instance (t : Bool) (e : Elementary) (top bot : List Bool) : Decidable (PieceFlips t e top bot) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- Bits above and below a row that alternate along each piece, the crossings of the row being
smoothed by `σ` from `0` on. -/
def RowFlips : List Elementary → (ℕ → Bool) → List Bool → List Bool → Prop
  | [], _, t, b => t = [] ∧ b = []
  | e :: s, σ, t, b => PieceFlips (σ 0) e (t.take (e.ends true)) (b.take (e.ends false)) ∧
      RowFlips s (fun n => σ ((if e.isCross then 1 else 0) + n)) (t.drop (e.ends true))
        (b.drop (e.ends false))

/-- A smoothed strand of a piece joins two of its ends. -/
theorem smoothThrough_lt {t : Bool} {e : Elementary} {side : Bool} {loc : ℕ}
    (h : loc < e.ends side) :
    (smoothThrough t e (side, loc)).2 < e.ends (smoothThrough t e (side, loc)).1 := by
  cases e <;> cases t <;> cases side <;>
    simp [smoothThrough, Elementary.ends, Elementary.through] at h ⊢ <;> omega

variable {s s₁ s₂ : List Elementary} {σ : ℕ → Bool} {t b t₁ t₂ b₁ b₂ : List Bool}

/-- The bits of a row have its numbers of ends. -/
theorem RowFlips.length : ∀ {s : List Elementary} {σ : ℕ → Bool} {t b : List Bool},
    RowFlips s σ t b → t.length = simpleEnds s true ∧ b.length = simpleEnds s false
  | [], _, _, _, ⟨ht, hb⟩ => by simp [ht, hb, simpleEnds]
  | e :: s, σ, t, b, ⟨⟨h₁, h₂, _⟩, hs⟩ => by
    obtain ⟨h₃, h₄⟩ := hs.length
    simp only [List.length_take, List.length_drop] at h₁ h₂ h₃ h₄
    simp only [simpleEnds_cons]
    omega

/-- Bits of two rows side by side. -/
theorem rowFlips_append (ht : t₁.length = simpleEnds s₁ true)
    (hb : b₁.length = simpleEnds s₁ false) :
    RowFlips (s₁ ++ s₂) σ (t₁ ++ t₂) (b₁ ++ b₂) ↔ RowFlips s₁ σ t₁ b₁ ∧
      RowFlips s₂ (fun n => σ (s₁.countP Elementary.isCross + n)) t₂ b₂ := by
  induction s₁ generalizing σ t₁ b₁ with
  | nil =>
    obtain rfl : t₁ = [] := List.length_eq_zero_iff.1 ht
    obtain rfl : b₁ = [] := List.length_eq_zero_iff.1 hb
    simp [RowFlips]
  | cons e s₁ ih =>
    rw [simpleEnds_cons] at ht hb
    simp only [List.cons_append, RowFlips]
    rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
      List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      ih (by simp; omega) (by simp; omega), and_assoc]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [List.countP_cons]
    cases e.isCross <;> simp [Nat.add_assoc, Nat.add_comm]

/-- Bits along vertical strands. -/
theorem rowFlips_replicate (k : ℕ) :
    RowFlips (List.replicate k .id) σ t b ↔ t.length = k ∧ t = b := by
  induction k generalizing σ t b with
  | zero => cases t <;> cases b <;> simp [RowFlips]
  | succ k ih =>
    rw [List.replicate_succ, RowFlips, ih]
    rcases t with _ | ⟨x, t⟩ <;> rcases b with _ | ⟨y, b⟩ <;>
      simp [PieceFlips, pieceBit, smoothThrough, Elementary.ends, Elementary.through]
    cases x <;> cases y <;> simp

/-- Bits of one piece. -/
theorem rowFlips_singleton {e : Elementary} :
    RowFlips [e] σ t b ↔ PieceFlips (σ 0) e t b := by
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨h₁, h₂⟩ := h.length
    have h := h.1
    rwa [List.take_of_length_le (by simp [simpleEnds] at h₁; omega),
      List.take_of_length_le (by simp [simpleEnds] at h₂; omega)] at h
  · rwa [List.take_of_length_le h.1.le, List.take_of_length_le h.2.1.le]
  · exact List.drop_of_length_le h.1.le
  · exact List.drop_of_length_le h.2.1.le

/-- Bits of a row, piece by piece. -/
theorem rowFlips_iff : RowFlips s σ t b ↔
    t.length = simpleEnds s true ∧ b.length = simpleEnds s false ∧
      ∀ s₁ e s₂, s = s₁ ++ e :: s₂ → PieceFlips (σ (s₁.countP Elementary.isCross)) e
        ((t.drop (simpleEnds s₁ true)).take (e.ends true))
        ((b.drop (simpleEnds s₁ false)).take (e.ends false)) := by
  induction s generalizing σ t b with
  | nil => simp [RowFlips, simpleEnds]
  | cons x s ih =>
    rw [RowFlips, ih]
    constructor
    · rintro ⟨⟨h₁, h₂, h₀⟩, h₃, h₄, h₅⟩
      simp only [List.length_take, List.length_drop] at h₁ h₂ h₃ h₄
      simp only [simpleEnds_cons]
      refine ⟨by omega, by omega, fun s₁ e s₂ heq => ?_⟩
      rcases s₁ with _ | ⟨y, s₁⟩
      · obtain ⟨rfl, rfl⟩ := by simpa using heq
        exact ⟨by simp [simpleEnds]; omega, by simp [simpleEnds]; omega,
          by simpa [simpleEnds] using h₀⟩
      · obtain ⟨rfl, heq'⟩ := List.cons.inj heq
        have h := h₅ s₁ e s₂ heq'
        simp only [List.drop_drop] at h
        rw [List.countP_cons, simpleEnds_cons, simpleEnds_cons]
        cases hx : x.isCross <;> simpa [hx, Nat.add_comm] using h
    · rintro ⟨h₁, h₂, h₃⟩
      simp only [simpleEnds_cons] at h₁ h₂
      refine ⟨by simpa [simpleEnds] using h₃ [] x s rfl, by simp; omega, by simp; omega,
        fun s₁ e s₂ heq => ?_⟩
      have h := h₃ (x :: s₁) e s₂ (by simp [heq])
      rw [List.countP_cons, simpleEnds_cons, simpleEnds_cons] at h
      simp only [List.drop_drop]
      cases hx : x.isCross <;> simpa [hx, Nat.add_comm] using h

variable {w : List (List Elementary)} {L : List (List Bool)}

/-- Bits on all lines of a word, one list for each from the top down, that alternate along the
smoothed pieces. -/
def IsSmoothColouring (w : List (List Elementary)) (σ : ℕ → Bool) (L : List (List Bool)) : Prop :=
  L.length = w.length + 1 ∧ L.getD w.length [] = [] ∧ ∀ j < w.length,
    RowFlips (layer w j) (fun n => σ (crossingsBefore w j [] + n)) (L.getD j [])
      (L.getD (j + 1) [])

/-- The bits on the only line of the empty word. -/
theorem isSmoothColouring_nil : IsSmoothColouring [] σ L ↔ L = [[]] := by
  constructor
  · rintro ⟨h, h', -⟩
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 h
    simpa using h'
  · rintro rfl
    exact ⟨rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩

/-- Bits on a word with a new row on top. -/
theorem isSmoothColouring_cons :
    IsSmoothColouring (s :: w) σ (t :: L) ↔ RowFlips s σ t (L.getD 0 []) ∧
      IsSmoothColouring w (fun n => σ (s.countP Elementary.isCross + n)) L := by
  have hb : ∀ j n, σ (crossingsBefore (s :: w) (j + 1) [] + n) =
      σ (s.countP Elementary.isCross + (crossingsBefore w j [] + n)) := fun j n => by
    simp [crossingsBefore, Nat.add_assoc]
  have hz : crossingsBefore (s :: w) 0 [] = 0 := by simp [crossingsBefore]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, by simpa using h₁, by simpa using h₂, fun j hj => ?_⟩
    · simpa [layer, hz] using h₃ 0 (Nat.succ_pos _)
    · have h := h₃ (j + 1) (by simpa using hj)
      simp only [hb] at h
      simpa [layer] using h
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    refine ⟨by simp [h₁], by simpa using h₂, ?_⟩
    rintro (_ | j) hj
    · simpa [layer, hz] using h₀
    · have h := h₃ j (by simpa using hj)
      simp only [hb]
      simpa [layer] using h

/-- The alternating value that bits on the lines give to an end. -/
def endBit (L : List (List Bool)) (g : ℕ × Bool × ℕ) : Bool :=
  xor g.2.1 ((L.getD (g.1 + if g.2.1 then 0 else 1) []).getD g.2.2 false)

/-- The bit at a place of a part of a list. -/
theorem getD_take_drop (l : List Bool) (o : ℕ) {n i : ℕ} (hi : i < n) :
    ((l.drop o).take n).getD i false = l.getD (o + i) false := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The value at an end of a piece from the bits above and below it. -/
theorem pieceBit_take_drop {j : ℕ} {e : Elementary} {x : Bool × ℕ} (hx : x.2 < e.ends x.1) :
    pieceBit (((L.getD j []).drop (simpleEnds s₁ true)).take (e.ends true))
        (((L.getD (j + 1) []).drop (simpleEnds s₁ false)).take (e.ends false)) x =
      endBit L (j, x.1, simpleEnds s₁ x.1 + x.2) := by
  obtain ⟨side, loc⟩ := x
  cases side <;>
    simp only [pieceBit, endBit, if_true, if_false, Bool.false_eq_true, Nat.add_zero,
      getD_take_drop _ _ hx]

/-- Bits on the lines give an alternating function. -/
theorem IsSmoothColouring.isFlipping (hw : IsSliced w 0 0) (h : IsSmoothColouring w σ L) :
    IsFlipping w σ (endBit L) := by
  refine ⟨fun g hg => ?_, fun j s₁ e s₂ hrow side loc hloc => ?_⟩
  · have ho := hg.isOuter hw
    obtain ⟨j, b, a⟩ := g
    cases b
    · simp [endBit, Sliced.cross]
    · simp only [isOuter, if_true, decide_eq_false_iff_not] at ho
      simp [endBit, Sliced.cross, show j - 1 + 1 = j by omega]
  · have hl := layer_eq_of_getElem? hrow
    obtain ⟨-, -, hpiece⟩ := rowFlips_iff.1 (h.2.2 j (List.getElem?_eq_some_iff.1 hrow).1)
    have := (hpiece s₁ e s₂ hl).2.2 side loc hloc
    rw [pieceBit_take_drop (smoothThrough_lt hloc), pieceBit_take_drop hloc] at this
    simpa [crossingsBefore] using this

/-- An alternating function gives bits on the lines. -/
theorem exists_isSmoothColouring (hw : IsSliced w 0 0) {β : ℕ × Bool × ℕ → Bool}
    (hβ : IsFlipping w σ β) :
    ∃ L, IsSmoothColouring w σ L ∧ ∀ g, IsEnd w g → endBit L g = β g := by
  let L : List (List Bool) := (List.range (w.length + 1)).map fun k =>
    (List.range (simpleEnds (layer w k) true)).map fun a => !β (k, true, a)
  have hget : ∀ k ≤ w.length, L.getD k [] =
      (List.range (simpleEnds (layer w k) true)).map fun a => !β (k, true, a) := fun k hk => by
    simp [L, List.getD_eq_getElem?_getD, show k < w.length + 1 by omega]
  have hlast : simpleEnds (layer w w.length) true = 0 := by simp [layer, simpleEnds]
  have hbot : ∀ j < w.length, simpleEnds (layer w j) false = simpleEnds (layer w (j + 1)) true := by
    intro j hj
    rcases Nat.lt_or_ge (j + 1) w.length with h | h
    · exact simpleEnds_layer_succ hw h
    · rw [show j + 1 = w.length by omega, hlast, simpleEnds_layer_last hw (by omega)]
  have hend : ∀ g, IsEnd w g → endBit L g = β g := fun g hg => by
    have hlen := lt_length_of_lt_simpleEnds hg
    have hcr := hβ.cross g hg
    obtain ⟨j, b, a⟩ := g
    simp only at hlen
    cases b
    · have ha : a < simpleEnds (layer w (j + 1)) true := hbot j hlen ▸ hg
      simp only [endBit, Bool.false_eq_true, if_false, hget (j + 1) hlen, Bool.false_xor]
      simp only [Sliced.cross, Bool.false_eq_true, if_false] at hcr
      simp [List.getD_eq_getElem?_getD, ha, hcr]
    · have ha : a < simpleEnds (layer w j) true := hg
      simp only [endBit, if_true, Nat.add_zero, hget j hlen.le]
      simp [List.getD_eq_getElem?_getD, ha]
  refine ⟨L, ⟨by simp [L], by rw [hget _ le_rfl, hlast]; rfl, fun j hj => ?_⟩, hend⟩
  refine rowFlips_iff.2 ⟨by rw [hget j hj.le]; simp, by rw [hget (j + 1) hj, hbot j hj]; simp,
    fun s₁ e s₂ hl => ?_⟩
  have hrow : w[j]? = some (s₁ ++ e :: s₂) := getElem?_of_layer_eq hl
  have hends : ∀ b, simpleEnds (layer w j) b =
      simpleEnds s₁ b + e.ends b + simpleEnds s₂ b := fun b => by
    rw [hl, simpleEnds_append_cons]
  refine ⟨?_, ?_, fun side loc hloc => ?_⟩
  · rw [hget j hj.le, hends true]
    simp
    omega
  · rw [hget (j + 1) hj, ← hbot j hj, hends false]
    simp
    omega
  · rw [pieceBit_take_drop (smoothThrough_lt hloc), pieceBit_take_drop hloc,
      hend _ (isEnd_of_piece hrow _ (smoothThrough_lt hloc)), hend _ (isEnd_of_piece hrow _ hloc)]
    simpa [crossingsBefore] using hβ.piece j s₁ e s₂ hrow side loc hloc

/-- Bits on the lines are determined by their values at the ends. -/
theorem IsSmoothColouring.ext {L' : List (List Bool)} (h : IsSmoothColouring w σ L)
    (h' : IsSmoothColouring w σ L') (he : ∀ g, IsEnd w g → endBit L g = endBit L' g) :
    L = L' := by
  refine List.ext_getElem (by rw [h.1, h'.1]) fun k hk hk' => ?_
  rw [← List.getD_eq_getElem L [] hk, ← List.getD_eq_getElem L' [] hk']
  rcases Nat.lt_or_ge k w.length with hkw | hkw
  · obtain ⟨hl, -⟩ := (h.2.2 k hkw).length
    obtain ⟨hl', -⟩ := (h'.2.2 k hkw).length
    refine List.ext_getElem (hl.trans hl'.symm) fun a ha ha' => ?_
    have hg : IsEnd w (k, true, a) := by
      show a < simpleEnds (layer w k) true
      omega
    have := he _ hg
    simp only [endBit, if_true, Nat.add_zero] at this
    rwa [List.getD_eq_getElem _ _ ha, List.getD_eq_getElem _ _ ha', Bool.xor_right_inj] at this
  · obtain rfl : k = w.length := by have := h.1; omega
    rw [h.2.1, h'.2.1]

variable {D : PD} {st : D.State}

/-- The bit of each circle. -/
def circleBits (L : {L // IsSmoothColouring w (stateBit st) L}) (c : D.Circle st) : Bool :=
  endBit L.1 (circleEnd w c)

/-- **Bits on the lines are functions on the circles.** -/
theorem bijective_circleBits (hw : IsSliced w 0 0) (hD : toPD w = D) :
    Bijective (circleBits (w := w) (st := st)) := by
  refine ⟨fun L L' h => Subtype.ext (L.2.ext L'.2 fun g hg => ?_), fun v => ?_⟩
  · obtain ⟨e, he⟩ := exists_isArcAt hw hD hg
    have := he.xor_circle (s := st) hw hD hg (L.2.isFlipping hw) (L'.2.isFlipping hw)
    rw [show endBit L.1 (circleEnd w (D.circleOf st e)) =
        endBit L'.1 (circleEnd w (D.circleOf st e)) from congrFun h _, Bool.xor_self] at this
    revert this
    cases endBit L.1 g <;> cases endBit L'.1 g <;> simp
  · obtain ⟨β, hβ, hv⟩ := exists_isFlipping hw hD v
    obtain ⟨L, hL, he⟩ := exists_isSmoothColouring hw hβ
    exact ⟨⟨L, hL⟩, funext fun c => (he _ (isEnd_circleEnd hw hD c)).trans (hv c)⟩

/-- The bits on the lines as the functions on the circles. -/
noncomputable def circleEquiv (hw : IsSliced w 0 0) (hD : toPD w = D) :
    {L // IsSmoothColouring w (stateBit st) L} ≃ (D.Circle st → Bool) :=
  Equiv.ofBijective circleBits (bijective_circleBits hw hD)

/-- **Every bit is that of the circle of its arc**, up to a change that does not depend on the
bits. -/
theorem IsArcAt.exists_endBit_eq (hw : IsSliced w 0 0) (hD : toPD w = D) {g : ℕ × Bool × ℕ}
    (hg : IsEnd w g) {e : D.Edge} (he : IsArcAt w g e) : ∃ f : Bool,
      ∀ L, endBit L.1 g = xor f (circleEquiv hw hD L (D.circleOf st e)) := by
  obtain ⟨L₀, -⟩ := (bijective_circleBits (st := st) hw hD).2 fun _ => false
  refine ⟨xor (endBit L₀.1 g) (circleEquiv hw hD L₀ (D.circleOf st e)), fun L => ?_⟩
  have := he.xor_circle hw hD hg (L.2.isFlipping hw) (L₀.2.isFlipping hw)
  simp only [circleEquiv, Equiv.ofBijective_apply, circleBits]
  revert this
  cases endBit L.1 g <;> cases endBit L₀.1 g <;>
    cases endBit L.1 (circleEnd w (D.circleOf st e)) <;>
    cases endBit L₀.1 (circleEnd w (D.circleOf st e)) <;> simp

end FoamCat
