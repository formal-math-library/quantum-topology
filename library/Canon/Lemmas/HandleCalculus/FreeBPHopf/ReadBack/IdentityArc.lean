/-
The identity diagram of a pair of ends fixes a layered state with a chord at this pair.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Planar
import Canon.Kirby.HandlebodyCategory

/-!
# The identity diagram on layered states

A bottom arc at a chord with neighbouring ends closes it on the first leg of the doubled integral
element, whose second leg continues on the top arc; the laws of layered operations give back the
state.

## Main results

* `HandleCalculus.FreeBP.LayeredLaws.cap_lam_absorb_right`: absorption from the right.
* `HandleCalculus.FreeBP.LayeredLaws.op_idDiagramOne`: the identity diagram fixes the state.
-/

open Kirby

namespace HandleCalculus.FreeBP

namespace LayeredLaws

variable {O : LayeredOps} (L : LayeredLaws O)

include L

theorem mate_cup_left {i : ℕ} {s : O.St} (h : i ≤ O.size s) : O.mate (O.cup i s) i = i + 1 :=
  (L.mate_cup i s h).1

omit L in
theorem isLeftEnd_short {i : ℕ} {s : O.St} (h : i + 1 < O.size s) (hm : O.mate s i = i + 1) :
    O.IsLeftEnd s i :=
  ⟨by omega, by omega⟩

/-- A maximum commutes with a maximum on its right. -/
theorem cap_comm_cap {i j : ℕ} {s : O.St} (h : i ≤ j) (h' : j + 4 ≤ O.size s) :
    O.cap j (O.cap i s) = O.cap i (O.cap (j + 2) s) :=
  L.act_act .cap .cap i (j + 2) s (by simp only [Gen.arity]; omega)
    (by simp only [Gen.arity]; omega)

/-- A maximum commutes with a minimum on its right. -/
theorem cap_comm_cup {i j : ℕ} {s : O.St} (h : i ≤ j) (h' : j + 2 ≤ O.size s) :
    O.cup j (O.cap i s) = O.cap i (O.cup (j + 2) s) :=
  L.act_act .cap .cup i (j + 2) s (by simp only [Gen.arity]; omega)
    (by simp only [Gen.arity]; omega)

/-- A maximum commutes with an integral element on its right. -/
theorem cap_comm_lam {i j : ℕ} {s : O.St} (h : i ≤ j) (h' : j + 2 ≤ O.size s) :
    O.lam j (O.cap i s) = O.cap i (O.lam (j + 2) s) :=
  L.act_act .cap .lam i (j + 2) s (by simp only [Gen.arity]; omega)
    (by simp only [Gen.arity]; omega)

/-- A minimum commutes with a maximum on its right. -/
theorem cup_comm_cap {i j : ℕ} {s : O.St} (h : i ≤ j) (h' : j + 2 ≤ O.size s) :
    O.cap (j + 2) (O.cup i s) = O.cup i (O.cap j s) :=
  L.act_act .cup .cap i j s (by simp only [Gen.arity]; omega)
    (by simp only [Gen.arity]; omega)

/-- A minimum commutes with a minimum on its right. -/
theorem cup_comm_cup {i j : ℕ} {s : O.St} (h : i ≤ j) (h' : j ≤ O.size s) :
    O.cup (j + 2) (O.cup i s) = O.cup i (O.cup j s) :=
  L.act_act .cup .cup i j s (by simp only [Gen.arity]; omega)
    (by simp only [Gen.arity]; omega)

/-- A maximum commutes with a band on its right. -/
theorem cap_comm_band {k i l : ℕ} {s : O.St} (h : i ≤ l) (h' : l + 2 ≤ O.size s) :
    O.band k l (O.cap i s) = O.cap i (O.band k (l + 2) s) :=
  L.act_band_left .cap k i (l + 2) s (by simp only [Gen.arity]; omega) h'

/-- A minimum commutes with a band on its right. -/
theorem cup_comm_band {k i l : ℕ} {s : O.St} (h : i ≤ l) (h' : l ≤ O.size s) :
    O.band k (l + 2) (O.cup i s) = O.cup i (O.band k l s) :=
  L.act_band_left .cup k i l s (by simp only [Gen.arity]; omega) h'

/-- A chord with neighbouring ends is absorbed by an integral element on its right. -/
theorem cap_lam_absorb_right {i : ℕ} {s : O.St} (h : i + 1 < O.size s)
    (hm : O.mate s i = i + 1) : O.cap (i + 1) (O.lam (i + 2) s) = O.lam i (O.erase i s) := by
  have hc := L.size_cup (i := i + 2) (s := s) (by omega)
  have e₀ : O.cap (i + 4) (O.lam (i + 3) (O.cup (i + 2) s)) = O.lam (i + 2) s := by
    rw [L.lam_absorb (i + 2) _ (by omega) (L.mate_cup_left (by omega)),
      L.erase_cup (i + 2) s (by omega)]
  have hQ : O.size (O.lam (i + 3) (O.cup (i + 2) s)) = O.size s + 4 := by
    rw [L.size_lam (by omega)]; omega
  rw [← e₀, ← L.cap_comm_cap (j := i + 2) (by omega) (by omega),
    ← L.cap_comm_lam (j := i + 1) (by omega) (by omega), L.zigzag_right (i + 1) s h]
  exact L.lam_absorb i s h hm

/-- A band of two chords inside a chord with neighbouring ends, through the doubling of the
chord. -/
theorem band_two_split {i : ℕ} {s : O.St} (h : i + 1 < O.size s) (hm : O.mate s i = i + 1) :
    O.band 2 (i + 1) s =
      O.cap (i + 3) (O.cap (i + 4) (O.band 2 (i + 5) (O.dbl i (O.dbl i s)))) := by
  have hl := isLeftEnd_short h hm
  obtain ⟨d1, d2, -⟩ := L.mate_dbl i s hl
  rw [hm] at d1 d2
  have hv := L.size_dbl i s hl
  have hl₁ : O.IsLeftEnd (O.dbl i s) (i + 1) := ⟨by omega, by omega⟩
  have m1 : O.mate (O.lam (i + 3) (O.dbl i s)) (i + 2) = i + 1 := by
    have e := L.mate_lam_other (i := i + 3) (x := i + 1) (s := O.dbl i s) (by omega) (by omega)
    rw [d2] at e
    have h' := L.mate_mate (O.lam (i + 3) (O.dbl i s)) (x := i + 1)
      (by rw [L.size_lam (by omega)]; omega)
    simp [insertShift] at e
    rwa [e] at h'
  have m3 : O.mate (O.lam (i + 3) (O.dbl i s)) (i + 3) = i + 4 := L.mate_lam_left (by omega)
  have e₁ : O.cap (i + 2) (O.lam (i + 3) (O.dbl i s)) = O.lam (i + 1) s := by
    have := L.cap_lam_absorb_right (i := i + 1) (s := O.dbl i s) (by omega) (by omega)
    rw [L.erase_dbl_inner i s hl] at this
    exact this
  have e₂ := L.dbl_merge_separate (i + 1) (i + 2) (O.lam (i + 3) (O.dbl i s))
    (by rw [L.size_lam (by omega)]; omega) m1 (by omega) (by rw [m3]; omega)
  rw [e₁] at e₂
  have e₃ := L.dbl_act .lam (i + 3) (i + 1) (O.dbl i s) hl₁ (by simp only [Gen.arity]; omega)
    (by rw [d2]; simp only [Apart, Gen.arity]; omega)
  rw [d2, ← L.dbl_assoc i s hl] at e₃
  simp only [genShift, dblGap, show i + 1 < i + 3 by omega, if_true,
    show ¬i + 3 ≤ i + 1 by omega, show ¬i + 3 ≤ i + 2 by omega, if_false] at e₃
  rw [e₃] at e₂
  exact e₂

/-- A bottom arc on a chord with neighbouring ends and a band of two chords give back the
chord. -/
theorem cap_band_two {i : ℕ} {s : O.St} (h : i + 1 < O.size s) (hm : O.mate s i = i + 1) :
    O.cap i (O.cap (i + 4) (O.band 2 (i + 1) s)) = s := by
  have hl := isLeftEnd_short h hm
  obtain ⟨d1, -, -⟩ := L.mate_dbl i s hl
  rw [hm] at d1
  have hv := L.size_dbl i s hl
  have hl₀ : O.IsLeftEnd (O.dbl i s) i := ⟨by omega, by omega⟩
  have hu := L.size_dbl i _ hl₀
  have hZ := L.size_band (k := 2) (l := i + 5) (s := O.dbl i (O.dbl i s)) (by omega)
  have hc4 := L.size_cap (i := i + 4) (s := O.band 2 (i + 5) (O.dbl i (O.dbl i s))) (by omega)
  have hc3 := L.size_cap (i := i + 3)
    (s := O.cap (i + 4) (O.band 2 (i + 5) (O.dbl i (O.dbl i s)))) (by omega)
  have hcup := L.size_cup (i := i + 2) (s := s) (by omega)
  have hW := L.size_band (k := 2) (l := i + 3) (s := O.cup (i + 2) s) (by omega)
  -- the arc joins the two outer copies into a minimum
  have e₀ : O.cap i (O.band 2 (i + 5) (O.dbl i (O.dbl i s))) =
      O.band 2 (i + 3) (O.cup (i + 2) s) := by
    rw [← L.cap_comm_band (l := i + 3) (by omega) (by omega), L.dbl_cap_left i _ hl₀, d1,
      L.erase_dbl_outer i s hl, show i + 1 + 2 - 1 = i + 2 by omega]
  have hY := L.size_cap (i := i + 2) (s := O.band 2 (i + 3) (O.cup (i + 2) s)) (by omega)
  -- the loop on one side of the turned band is the loop on the other side
  have e₁ : O.cap (i + 6) (O.band 2 (i + 3) (O.cup (i + 2) s)) =
      O.cap (i + 2) (O.band 2 (i + 3) (O.cup (i + 2) s)) := by
    have hC := L.size_cup (i := i + 3) (s := O.cup (i + 2) s) (by omega)
    have hC' := L.size_cup (i := i + 4) (s := O.cup (i + 3) (O.cup (i + 2) s)) (by omega)
    have hB := L.size_band (k := 2) (l := i + 5)
      (s := O.cup (i + 4) (O.cup (i + 3) (O.cup (i + 2) s))) (by omega)
    have hB' := L.size_cap (i := i + 4)
      (s := O.band 2 (i + 5) (O.cup (i + 4) (O.cup (i + 3) (O.cup (i + 2) s)))) (by omega)
    have hD := L.size_band (k := 2) (l := i + 3) (s := O.cup (i + 2) s) (by omega)
    have e : O.cap (i + 10) (O.band 2 (i + 5) (O.cup (i + 4) (O.cup (i + 3) (O.cup (i + 2) s)))) =
        O.band 2 (i + 5) (O.cap (i + 6) (O.cup (i + 4) (O.cup (i + 3) (O.cup (i + 2) s)))) :=
      (L.act_band_right .cap 2 (i + 5) (i + 6) _ (by omega) (by simp only [Gen.arity]; omega)).symm
    conv_lhs => rw [← L.band_turn 2 (i + 3) (O.cup (i + 2) s) (by omega)]
    change O.cap (i + 6) (O.cap (i + 3) (O.cap (i + 4) (O.band 2 (i + 5)
      (O.cup (i + 4) (O.cup (i + 3) (O.cup (i + 2) s)))))) = _
    rw [L.cap_comm_cap (i := i + 3) (j := i + 6) (by omega) (by omega),
      L.cap_comm_cap (i := i + 4) (j := i + 8) (by omega) (by omega), e,
      L.cup_comm_cap (i := i + 4) (j := i + 4) (by omega) (by omega),
      L.zigzag_left (i + 3) _ (by omega),
      L.cup_comm_cup (i := i + 2) (j := i + 2) (by omega) (by omega),
      L.cup_comm_band (i := i + 2) (l := i + 3) (by omega) (by omega),
      L.cup_comm_cap (i := i + 2) (j := i + 2) (by omega) (by omega)]
    exact L.zigzag_left (i + 2) _ (by omega)
  -- the inner loop is the integral element closed
  have e₂ : O.cap (i + 4) (O.band 2 (i + 3) (O.cup (i + 2) s)) =
      O.cup (i + 3) (O.cup (i + 2) s) := by
    have hm' := L.mate_lam_left (i := i + 3) (s := O.cup (i + 2) s) (by omega)
    have hs' := L.size_lam (i := i + 3) (s := O.cup (i + 2) s) (by omega)
    rw [O.band_succ_succ, O.band_one, show i + 3 + 0 = i + 3 from rfl,
      show i + 4 = i + 3 + 1 from rfl, L.dbl_close (i + 3) _ (by omega) hm',
      L.cap_lam (i + 3) _ (by omega)]
  rw [L.band_two_split h hm, ← L.cap_comm_cap (i := i) (j := i + 2) (by omega) (by omega),
    ← L.cap_comm_cap (i := i) (j := i + 1) (by omega) (by omega),
    ← L.cap_comm_cap (i := i) (j := i + 2) (by omega) (by omega), e₀,
    L.cap_comm_cap (i := i + 1) (j := i + 2) (by omega) (by omega),
    L.cap_comm_cap (i := i + 2) (j := i + 4) (by omega) (by omega), e₁,
    L.cap_comm_cap (i := i + 2) (j := i + 2) (by omega) (by omega), e₂,
    L.zigzag_right (i + 2) _ (by omega), L.zigzag_right (i + 1) s h]

/-- The identity diagram fixes a state with a chord at its pair of ends. -/
theorem op_idDiagramOne {i : ℕ} {s : O.St} (h : i + 1 < O.size s) (hm : O.mate s i = i + 1) :
    O.op idDiagramOne i s = s := by
  have hb := L.size_band (k := 2) (l := i + 1) (s := s) (by omega)
  have hc := L.size_cap (i := i + 4) (s := O.band 2 (i + 1) s) (by omega)
  have e : O.band 2 (i + 1) (O.cup (i + 2) s) = O.cup (i + 6) (O.band 2 (i + 1) s) :=
    L.act_band_right .cup 2 (i + 1) (i + 2) s (by omega) (by simp only [Gen.arity]; omega)
  change O.cap i (O.cap (i + 3) (O.cap (i + 4) (O.band 2 (i + 1) (O.cup (i + 2) s)))) = s
  rw [e, ← L.cap_comm_cup (i := i + 4) (j := i + 4) (by omega) (by omega),
    L.zigzag_right (i + 3) _ (by omega)]
  exact L.cap_band_two h hm

end LayeredLaws

end HandleCalculus.FreeBP
