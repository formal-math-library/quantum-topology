/-
Dotted unknots on layered states.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Planar

/-!
# The moves of dotted unknots

Crossings, maxima and minima pass a dotted unknot around them, and a dotted unknot slides around
nested maxima.

## Main results

* `HandleCalculus.FreeBP.LayeredLaws.ring_cross`, `ring_push_cap`, `ring_push_cup`, `ring_turn`.
-/

namespace HandleCalculus.FreeBP.LayeredLaws

variable {O : LayeredOps} (L : LayeredLaws O)

include L

/-- A crossing of two strands through a dotted unknot passes it. -/
theorem ring_cross (o : Bool) (a b l : ℕ) (s : O.St) (h : l + (a + 2 + b) ≤ O.size s) :
    O.cross o (l + a) (O.op (.ring (a + 2 + b)) l s) =
      O.op (.ring (a + 2 + b)) l (O.cross o (l + a) s) := by
  have hB := L.size_band (k := a + 2 + b) (l := l) (s := s) (by omega)
  have e := L.piece_run (fits_nestedCapProg (a + 2 + b)) (.gen (.cross o)) (l + a)
    (l + (a + 2 + b)) (O.band (a + 2 + b) l s)
    (by simp only [Piece.arity, Gen.arity]; omega) (by omega)
  simp only [Piece.arity, Piece.coarity, Gen.arity, Gen.coarity, Nat.add_sub_cancel,
    LayeredOps.piece] at e
  change O.act (.cross o) (l + a) _ = _
  rw [O.op_ring, O.op_ring, ← e]
  change O.run _ _ (O.cross o (l + a) _) = O.run _ _ (O.band _ _ (O.cross o (l + a) s))
  rw [L.band_cross o a b l s (by omega),
    L.act_band_right (.cross o) (a + 2 + b) l (l + a) s (by omega)
      (by simp only [Gen.arity]; omega)]
  have hm := L.nestedCap_cross o a b (l + (a + 2 + b)) (O.band (a + 2 + b) l s) (by omega)
  rw [show b + 2 + a = a + 2 + b by omega] at hm
  rw [show l + a + 2 + (b + b) = l + (a + 2 + b) + b by omega, hm,
    show l + (a + 2 + b) + b + 2 + (a + a) = l + a + 2 * (a + 2 + b) by omega]

/-- A maximum is pushed through a dotted unknot. -/
theorem ring_push_cap (a b l : ℕ) (s : O.St) (h : l + (a + 2 + b) ≤ O.size s) :
    O.cap (l + a) (O.op (.ring (a + 2 + b)) l s) =
      O.op (.ring (a + b)) l (O.cap (l + a) s) := by
  have hB := L.size_band (k := a + 2 + b) (l := l) (s := s) (by omega)
  have hB' := L.size_band (k := a + b) (l := l) (s := s) (by omega)
  have e := L.piece_run (fits_nestedCapProg (a + 2 + b)) (.gen .cap) (l + a)
    (l + (a + 2 + b)) (O.band (a + 2 + b) l s)
    (by simp only [Piece.arity, Gen.arity]; omega) (by omega)
  simp only [Piece.arity, Piece.coarity, Gen.arity, Gen.coarity,
    LayeredOps.piece] at e
  rw [show l + (a + 2 + b) + 0 - 2 = l + (a + b) by omega] at e
  have hm := L.nestedCap_cup_left a b (l + (a + b)) (O.band (a + b) l s) (by omega)
  rw [show b + 2 + a = a + 2 + b by omega, show b + a = a + b by omega] at hm
  change O.act .cap (l + a) _ = _
  rw [O.op_ring, O.op_ring, ← e]
  change O.run _ _ (O.cap (l + a) _) = O.run _ _ (O.band _ _ (O.cap (l + a) s))
  rw [L.band_cap_left a b l s (by omega),
    L.act_band_right .cap (a + b) l (l + a) s (by omega) (by simp only [Gen.arity]; omega),
    show l + a + (b + b) = l + (a + b) + b by omega, hm,
    show l + (a + b) + b + (a + a) = l + a + 2 * (a + b) by omega]

/-- A minimum is pushed through a dotted unknot. -/
theorem ring_push_cup (a b l : ℕ) (s : O.St) (h : l + (a + b) ≤ O.size s) :
    O.op (.ring (a + 2 + b)) l (O.cup (l + a) s) =
      O.cup (l + a) (O.op (.ring (a + b)) l s) := by
  have hB := L.size_band (k := a + 2 + b) (l := l) (s := s) (by omega)
  have hB' := L.size_band (k := a + b) (l := l) (s := s) (by omega)
  have e := L.piece_run (fits_nestedCapProg (a + b)) (.gen .cup) (l + a)
    (l + (a + b)) (O.band (a + b) l s)
    (by simp only [Piece.arity, Gen.arity]; omega) (by omega)
  simp only [Piece.arity, Piece.coarity, Gen.arity, Gen.coarity,
    LayeredOps.piece] at e
  rw [show l + (a + b) + 2 - 0 = l + (a + 2 + b) by omega] at e
  have hm := L.nestedCap_cup_right a b (l + (a + 2 + b)) (O.band (a + 2 + b) l s) (by omega)
  rw [show b + 2 + a = a + 2 + b by omega, show b + a = a + b by omega,
    show l + (a + 2 + b) + b = l + a + 2 + (b + b) by omega,
    L.band_cap_right a b l s (by omega)] at hm
  change _ = O.act .cup (l + a) _
  rw [O.op_ring, O.op_ring, ← e,
    L.act_band_right .cup (a + 2 + b) l (l + a) s (by omega) (by simp only [Gen.arity]; omega),
    show l + a + 2 * (a + 2 + b) = l + a + 2 + (b + b) + 2 + (a + a) by omega]
  exact hm

/-- A dotted unknot slides around nested maxima. -/
theorem ring_turn (n l : ℕ) (s : O.St) (h : l + (n + n) ≤ O.size s) :
    O.run (nestedCapProg n) l (O.op (.ring n) l s) =
      O.run (nestedCapProg n) l (O.op (.ring n) (l + n) s) := by
  have hU := L.size_nestedCup (n := n) (l := l) (s := s) (by omega)
  have hC := fits_nestedCapProg n
  have hB := L.size_band (k := n) (l := l + n) (s := O.run (nestedCupProg n) l s) (by omega)
  have hB' := L.size_band (k := n) (l := l + n) (s := s) (by omega)
  have e₁ := L.runProg_comm hC hC l n (O.band n (l + n) (O.run (nestedCupProg n) l s)) (by omega)
  rw [L.band_turn n l s (by omega), Nat.add_zero,
    show l + (n + n) + n = l + n + (2 * n) by omega] at e₁
  have e₂ := L.piece_run hC (.band n) (l + n) (l + n) (O.run (nestedCupProg n) l s)
    (by simp only [Piece.arity]; omega) (by omega)
  simp only [Piece.arity, Piece.coarity, Nat.sub_zero, LayeredOps.piece] at e₂
  rw [L.nestedCap_nestedCup_left n l s (by omega)] at e₂
  rw [e₂] at e₁
  have e₃ := L.runProg_comm hC hC l 0 (O.band n (l + n) s) (by omega)
  simp only [Nat.add_zero] at e₃
  rw [O.op_ring, O.op_ring, e₁, e₃, Nat.add_assoc]

end HandleCalculus.FreeBP.LayeredLaws
