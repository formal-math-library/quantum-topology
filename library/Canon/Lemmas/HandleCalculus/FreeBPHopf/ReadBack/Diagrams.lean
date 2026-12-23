/-
The diagrams of the handle generators on layered states.
-/
import Canon.Kirby.HandlebodyGenerators
import Canon.Lemmas.HandleCalculus.FreeBPHopf.ReadBack.IdentityArc

/-!
# The diagrams of the generators on layered states

On a chord with neighbouring ends the diagram of the coproduct is the doubling followed by the
crossing that separates the two copies, the diagram of the counit is the erasing, and the diagram
of the integral element is a new chord with this element.

## Main results

* `HandleCalculus.FreeBP.LayeredLaws.op_idDiagram`: identity diagrams fix states of short chords.
* `HandleCalculus.FreeBP.LayeredLaws.op_comulDiagram`, `op_counitDiagram`,
  `op_cointegralDiagram`: the coproduct, the counit and the integral element.
-/

open Kirby

namespace HandleCalculus.FreeBP

/-- The `n` pairs of ends from the position `i` on are chords. -/
def ShortChords (O : LayeredOps) (i n : ℕ) (s : O.St) : Prop :=
  i + 2 * n ≤ O.size s ∧ ∀ r < n, O.mate s (i + 2 * r) = i + 2 * r + 1

namespace LayeredLaws

variable {O : LayeredOps} (L : LayeredLaws O)

include L

/-- Identity diagrams fix states with chords at their pairs of ends. -/
theorem op_idDiagram : ∀ (n : ℕ) {i : ℕ} {s : O.St}, ShortChords O i n s →
    O.op (idDiagram n) i s = s
  | 0, _, _, _ => rfl
  | n + 1, i, s, h => by
    change O.op ((idDiagram n).tensor idDiagramOne) i s = s
    rw [O.op_tensor, op_idDiagram n ⟨by have := h.1; omega, fun r hr => h.2 r (by omega)⟩]
    exact L.op_idDiagramOne (by have := h.1; omega) (h.2 n (by omega))

/-- The diagram of the counit erases the chord. -/
theorem op_counitDiagram {i : ℕ} {s : O.St} (h : i + 1 < O.size s) (hm : O.mate s i = i + 1) :
    O.op (((KirbyDiagram.id 1).tensor (KirbyDiagram.ring 1)).comp KirbyDiagram.cap) i s =
      O.erase i s := by
  have hs := L.size_erase i s (isLeftEnd_short h hm)
  change O.cap i (O.cap (i + 2) (O.lam (i + 1) s)) = _
  rw [L.lam_absorb i s h hm, L.cap_lam i _ (by omega)]

/-- The diagram of the integral element puts in a chord with this element. -/
theorem op_cointegralDiagram {i : ℕ} {s : O.St} (h : i ≤ O.size s) :
    O.op (KirbyDiagram.cup.comp ((KirbyDiagram.id 1).tensor (KirbyDiagram.ring 1))) i s =
      O.lam i s := by
  have hc := L.size_cup h
  change O.cap (i + 2) (O.lam (i + 1) (O.cup i s)) = _
  rw [L.lam_absorb i _ (by omega) (L.mate_cup_left h), L.erase_cup i s h]

/-- A bottom arc on a chord with neighbouring ends and a band of three chords double the chord. -/
theorem cap_band_three {i : ℕ} {s : O.St} (h : i + 1 < O.size s) (hm : O.mate s i = i + 1) :
    O.cap i (O.cap (i + 6) (O.band 3 (i + 1) s)) = O.dbl i s := by
  have hB := L.size_band (k := 2) (l := i + 1) (s := s) (by omega)
  have hc := L.size_cap (i := i + 4) (s := O.band 2 (i + 1) s) (by omega)
  have m2 : O.mate (O.band 2 (i + 1) s) (i + 2) = i + 3 :=
    L.mate_band_inside (j := 1) (by omega) (by omega)
  have hl₂ : O.IsLeftEnd (O.band 2 (i + 1) s) (i + 2) := ⟨by omega, by omega⟩
  have m4 : O.mate (O.cap (i + 4) (O.band 2 (i + 1) s)) (i + 2) = i + 3 := by
    have e := L.mate_act_apart .cap (i + 4) (O.band 2 (i + 1) s) (i + 2)
      (by simp only [Gen.arity]; omega) (by omega)
      (by rw [m2]; simp only [Apart, Gen.arity]; omega)
    rw [m2] at e
    simpa [genShift] using e
  have e₁ := L.dbl_act .cap (i + 4) (i + 2) (O.band 2 (i + 1) s) hl₂
    (by simp only [Gen.arity]; omega) (by rw [m2]; simp only [Apart, Gen.arity]; omega)
  rw [m2] at e₁
  simp only [genShift, dblGap, show i + 2 < i + 4 by omega, if_true,
    show ¬i + 4 ≤ i + 2 by omega, show ¬i + 4 ≤ i + 3 by omega, if_false] at e₁
  have e₂ := L.dbl_act .cap i (i + 2) (O.cap (i + 4) (O.band 2 (i + 1) s))
    ⟨by omega, by omega⟩ (by simp only [Gen.arity]; omega)
    (by rw [m4]; simp only [Apart, Gen.arity]; omega)
  rw [m4] at e₂
  simp only [genShift, dblGap, Gen.arity, Gen.coarity, show ¬i + 2 < i by omega, if_false,
    show i ≤ i + 2 by omega, if_true, Nat.add_zero, Nat.add_sub_cancel] at e₂
  rw [show O.act .cap i (O.cap (i + 4) (O.band 2 (i + 1) s)) = s from L.cap_band_two h hm] at e₂
  exact (e₂.trans (congrArg (O.cap i) e₁)).symm

/-- The diagram of the coproduct doubles the chord and separates the copies. -/
theorem op_comulDiagram {i : ℕ} {s : O.St} (h : i + 1 < O.size s) (hm : O.mate s i = i + 1) :
    O.op ((((KirbyDiagram.id 2).tensor (KirbyDiagram.nestedCup 2)).comp
        ((((KirbyDiagram.id 1).tensor (KirbyDiagram.ring 3)).comp
          (KirbyDiagram.cap.tensor (KirbyDiagram.id 2))).tensor (KirbyDiagram.id 2))).comp
      ((KirbyDiagram.id 1).tensor (KirbyDiagram.crossing 2 1))) i s =
      O.cross true (i + 1) (O.cross true (i + 2) (O.dbl i s)) := by
  have hB := L.size_band (k := 3) (l := i + 1) (s := s) (by omega)
  have hc₀ := L.size_cup (i := i + 2) (s := s) (by omega)
  have hc₁ := L.size_cup (i := i + 8) (s := O.band 3 (i + 1) s) (by omega)
  have hc₂ := L.size_cap (i := i + 6) (s := O.band 3 (i + 1) s) (by omega)
  have hc₃ := L.size_cup (i := i + 6) (s := O.cap (i + 6) (O.band 3 (i + 1) s)) (by omega)
  have hc₄ := L.size_cap (i := i + 5)
    (s := O.cup (i + 6) (O.cap (i + 6) (O.band 3 (i + 1) s))) (by omega)
  have e₁ : O.band 3 (i + 1) (O.cup (i + 3) (O.cup (i + 2) s)) =
      O.cup (i + 9) (O.cup (i + 8) (O.band 3 (i + 1) s)) :=
    (L.act_band_right .cup 3 (i + 1) (i + 3) _ (by omega) (by simp only [Gen.arity]; omega)).trans
      (congrArg (O.cup (i + 9))
        (L.act_band_right .cup 3 (i + 1) (i + 2) s (by omega)
          (by simp only [Gen.arity]; omega)))
  change O.cross true (i + 1) (O.cross true (i + 2) (O.cap i (O.cap (i + 4) (O.cap (i + 5)
    (O.cap (i + 6) (O.band 3 (i + 1) (O.cup (i + 3) (O.cup (i + 2) s)))))))) = _
  rw [e₁, ← L.cap_comm_cup (i := i + 6) (j := i + 7) (by omega) (by omega),
    ← L.cap_comm_cup (i := i + 6) (j := i + 6) (by omega) (by omega),
    ← L.cap_comm_cup (i := i + 5) (j := i + 5) (by omega) (by omega),
    L.zigzag_right (i + 4) _ (by omega), L.zigzag_right (i + 5) _ (by omega),
    L.cap_band_three h hm]

end LayeredLaws

end HandleCalculus.FreeBP
