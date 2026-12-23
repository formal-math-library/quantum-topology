/-
Nested maxima and minima of layered states, and bands among them.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Moves.Natural

/-!
# Nested maxima and minima and bands

Nested maxima and minima straighten, crossings, minima and maxima slide around nested maxima to
their mirror places, a band takes a crossing, minimum or maximum of two parallel chords to the
other side, and a band may be turned.

## Main results

* `HandleCalculus.FreeBP.LayeredLaws.nestedCap_nestedCup_left`: straightening.
* `HandleCalculus.FreeBP.LayeredLaws.band_cross`, `band_cap_left`, `band_cap_right`: parallel
  chords of a band.
* `HandleCalculus.FreeBP.LayeredLaws.band_turn`: a band turned.
-/

namespace HandleCalculus.FreeBP

namespace LayeredOps

variable (O : LayeredOps)

theorem runProg_nestedCap_succ (n l : ℕ) (s : O.St) :
    O.run (nestedCapProg (n + 1)) l s = O.run (nestedCapProg n) l (O.cap (l + n) s) := rfl

theorem runProg_nestedCup_succ (n l : ℕ) (s : O.St) :
    O.run (nestedCupProg (n + 1)) l s = O.cup (l + n) (O.run (nestedCupProg n) l s) := by
  rw [nestedCupProg, O.runProg_append]
  rfl

/-- The inner maxima first. -/
theorem runProg_nestedCap_add (j : ℕ) : ∀ (i l : ℕ) (s : O.St),
    O.run (nestedCapProg (j + i)) l s =
      O.run (nestedCapProg j) l (O.run (nestedCapProg i) (l + j) s)
  | 0, _, _ => rfl
  | i + 1, l, s => by
    rw [← Nat.add_assoc, runProg_nestedCap_succ, runProg_nestedCap_succ, runProg_nestedCap_add j i,
      Nat.add_assoc]

theorem runProg_nestedCap_two (l : ℕ) (s : O.St) :
    O.run (nestedCapProg 2) l s = O.cap l (O.cap (l + 1) s) := rfl

theorem runProg_nestedCap_one (l : ℕ) (s : O.St) : O.run (nestedCapProg 1) l s = O.cap l s := rfl

theorem runProg_nestedCap_succ_outer : ∀ (n l : ℕ) (s : O.St),
    O.run (nestedCapProg (n + 1)) l s = O.cap l (O.run (nestedCapProg n) (l + 1) s)
  | 0, _, _ => rfl
  | n + 1, l, s => by
    rw [runProg_nestedCap_succ, runProg_nestedCap_succ_outer n, runProg_nestedCap_succ]
    rw [Nat.add_right_comm l 1 n, Nat.add_assoc]

end LayeredOps

namespace LayeredLaws

variable {O : LayeredOps} (L : LayeredLaws O)

include L

theorem size_cap {i : ℕ} {s : O.St} (h : i + 2 ≤ O.size s) :
    O.size (O.cap i s) = O.size s - 2 :=
  (L.size_act .cap i s h).trans (by simp only [Gen.arity, Gen.coarity]; omega)

theorem size_cup {i : ℕ} {s : O.St} (h : i ≤ O.size s) :
    O.size (O.cup i s) = O.size s + 2 :=
  (L.size_act .cup i s h).trans (by simp only [Gen.arity, Gen.coarity]; omega)

theorem size_nestedCap {n l : ℕ} {s : O.St} (h : l + (n + n) ≤ O.size s) :
    O.size (O.run (nestedCapProg n) l s) = O.size s - (n + n) := by
  rw [L.size_run' (fits_nestedCapProg n) h]
  omega

theorem size_nestedCup {n l : ℕ} {s : O.St} (h : l ≤ O.size s) :
    O.size (O.run (nestedCupProg n) l s) = O.size s + (n + n) := by
  rw [L.size_run' (fits_nestedCupProg n) (by omega)]
  omega

theorem cap_cross (o : Bool) (i : ℕ) (s : O.St) (h : i + 3 ≤ O.size s) :
    O.cap (i + 1) (O.cross o i s) = O.cap i (O.cross (!o) (i + 1) s) := by
  have e := L.cap_slide o i (O.cross (!o) (i + 1) s) (by rw [L.size_cross _ (by omega)]; omega)
  have e' := L.cross_inv (!o) (i + 1) s (by omega)
  rw [Bool.not_not] at e'
  rw [e'] at e
  exact e

/-- A crossing slides around two nested maxima. -/
theorem cap_cap_cross (o : Bool) (i : ℕ) (s : O.St) (h : i + 4 ≤ O.size s) :
    O.cap i (O.cap (i + 1) (O.cross o i s)) = O.cap i (O.cap (i + 1) (O.cross o (i + 2) s)) := by
  have hc : ∀ t : O.St, O.size t = O.size s →
      O.cap i (O.cap i t) = O.cap i (O.cap (i + 2) t) := fun t ht =>
    L.act_act .cap .cap i (i + 2) t (by simp [Gen.arity]) (by simp only [Gen.arity]; omega)
  have e := L.cap_cross o (i + 1) s (by omega)
  have e' := L.cap_cross (!o) (i + 1) s (by omega)
  rw [Bool.not_not] at e'
  rw [L.cap_cross o i s (by omega),
    hc _ (L.size_cross _ (by omega)),
    show i + 2 = i + 1 + 1 by omega, e']

/-- A crossing slides around nested maxima to the mirror place. -/
theorem nestedCap_cross (o : Bool) (i j m : ℕ) (s : O.St)
    (h : m + (j + 2 + i) + (j + 2 + i) ≤ O.size s) :
    O.run (nestedCapProg (j + 2 + i)) m (O.cross o (m + j) s) =
      O.run (nestedCapProg (j + 2 + i)) m (O.cross o (m + j + 2 + (i + i)) s) := by
  simp only [O.runProg_nestedCap_add, O.runProg_nestedCap_two]
  rw [show m + (j + 2) = m + j + 2 by omega]
  have hf := fits_nestedCapProg i
  have e₁ := L.piece_run hf (.gen (.cross o)) (m + j) (m + j + 2) s
    (by simp only [Piece.arity, Gen.arity]; omega) (by omega)
  simp only [Piece.arity, Piece.coarity, Gen.arity, Gen.coarity, Nat.add_sub_cancel,
    LayeredOps.piece] at e₁
  have e₂ := L.runProg_comm hf
    (Prog.Fits.single (a := 2) (i := 0) (P := .gen (.cross o)) (Nat.le_refl _)) (m + j + 2) 0 s
    (by omega)
  simp only [Nat.add_zero, O.runProg_cons, O.runProg_nil, LayeredOps.piece] at e₂
  rw [e₁, ← e₂, L.cap_cap_cross o (m + j) _ (by rw [L.size_nestedCap (by omega)]; omega)]

/-- A minimum among the left ends of nested maxima is a maximum on their mirror ends. -/
theorem nestedCap_cup_left (i j m : ℕ) (s : O.St)
    (h : m + (j + i) + (j + 2 + i) ≤ O.size s) :
    O.run (nestedCapProg (j + 2 + i)) m (O.cup (m + j) s) =
      O.run (nestedCapProg (j + i)) m (O.cap (m + j + (i + i)) s) := by
  simp only [O.runProg_nestedCap_add, O.runProg_nestedCap_two]
  rw [show m + (j + 2) = m + j + 2 by omega]
  have hf := fits_nestedCapProg i
  have e₁ := L.piece_run hf (.gen .cup) (m + j) (m + j) s
    (by simp only [Piece.arity, Gen.arity]; omega) (by omega)
  simp only [Piece.arity, Piece.coarity, Gen.arity, Gen.coarity, Nat.sub_zero,
    LayeredOps.piece] at e₁
  have e₂ := L.runProg_comm hf
    (Prog.Fits.single (a := 2) (i := 0) (P := .gen .cap) (Nat.le_refl _)) (m + j) 0 s
    (by omega)
  simp only [Nat.add_zero, O.runProg_cons, O.runProg_nil, LayeredOps.piece] at e₂
  rw [e₁, ← e₂]
  exact congrArg (fun t => O.run (nestedCapProg j) m (O.cap (m + j) t))
    (L.zigzag_left (m + j) _ (by rw [L.size_nestedCap (by omega)]; omega))

/-- A minimum among the right ends of nested maxima is a maximum on their mirror ends. -/
theorem nestedCap_cup_right (i j m : ℕ) (s : O.St)
    (h : m + (j + 2 + i) + (j + i) ≤ O.size s) :
    O.run (nestedCapProg (j + 2 + i)) m (O.cup (m + j + 2 + (i + i)) s) =
      O.run (nestedCapProg (j + i)) m (O.cap (m + j) s) := by
  simp only [O.runProg_nestedCap_add, O.runProg_nestedCap_two]
  rw [show m + (j + 2) = m + j + 2 by omega]
  have hf := fits_nestedCapProg i
  have e₁ := L.runProg_comm hf
    (Prog.Fits.single (a := 0) (i := 0) (P := .gen .cup) (Nat.le_refl _)) (m + j + 2) 0 s
    (by omega)
  simp only [Nat.add_zero, O.runProg_cons, O.runProg_nil, LayeredOps.piece] at e₁
  have e₂ := L.piece_run hf (.gen .cap) (m + j) (m + j + 2) s
    (by simp only [Piece.arity, Gen.arity]; omega) (by omega)
  simp only [Piece.arity, Piece.coarity, Gen.arity, Gen.coarity, LayeredOps.piece] at e₂
  rw [show m + j + 2 + 0 - 2 = m + j by omega] at e₂
  rw [← e₁, e₂]
  have hz := L.zigzag_right (m + j + 1) (O.run (nestedCapProg i) (m + j + 2) s)
    (by rw [L.size_nestedCap (by omega)]; omega)
  exact congrArg (fun t => O.run (nestedCapProg j) m (O.cap (m + j) t)) hz

/-- Nested minima straighten with nested maxima on their right. -/
theorem nestedCap_nestedCup_left : ∀ (n l : ℕ) (s : O.St), l + n ≤ O.size s →
    O.run (nestedCapProg n) (l + n) (O.run (nestedCupProg n) l s) = s := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro l s h
    have hu := L.size_nestedCup (n := n) (l := l) (s := s) (by omega)
    rw [O.runProg_nestedCup_succ, O.runProg_nestedCap_succ_outer]
    have e := L.piece_run (fits_nestedCapProg n) (.gen .cup) (l + n) (l + n)
      (O.run (nestedCupProg n) l s) (by simp only [Piece.arity, Gen.arity]; omega) (by omega)
    simp only [Piece.arity, Piece.coarity, Gen.arity, Gen.coarity, Nat.sub_zero,
      LayeredOps.piece] at e
    rw [ih l s (by omega)] at e
    rw [show l + (n + 1) + 1 = l + n + 2 by omega, e]
    exact L.zigzag_left (l + n) s (by omega)

/-- Doubling any chord of a band gives the next band. -/
theorem dbl_band_chord : ∀ (k i l : ℕ) (s : O.St), i ≤ k → l ≤ O.size s →
    O.dbl (l + i) (O.band (k + 1) l s) = O.band (k + 2) l s := by
  intro k
  induction k with
  | zero =>
    intro i l s hi h
    obtain rfl : i = 0 := by omega
    rfl
  | succ k ih =>
    intro i l s hi h
    rcases (show i = k + 1 ∨ i = k ∨ i < k by omega) with rfl | rfl | hik
    · rfl
    · rw [O.band_succ_succ, O.band_succ_succ]
      exact L.dbl_assoc _ _ (L.isLeftEnd_band h (by omega))
    · have e := L.dbl_dbl (l + k) (l + i) (O.band (k + 1) l s) (L.isLeftEnd_band h (by omega))
        (L.isLeftEnd_band h (by omega)) (by omega)
      rw [ih i l s (by omega) h, L.mate_band_inner h, L.mate_band_inside h (by omega)] at e
      rw [O.band_succ_succ, O.band_succ_succ]
      convert e using 2 <;> simp only [dblShift] <;> split_ifs <;> omega

/-- Erasing any chord of a band gives the band before it. -/
theorem erase_band_chord (k i l : ℕ) (s : O.St) (hi : i ≤ k) (h : l ≤ O.size s) :
    O.erase (l + i) (O.band (k + 1) l s) = O.band k l s := by
  cases k with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ k =>
    rcases Nat.lt_or_ge i (k + 1) with hik | hik
    · rw [← L.dbl_band_chord k i l s (by omega) h]
      exact L.erase_dbl_outer _ _ (L.isLeftEnd_band h (by omega))
    · obtain rfl : i = k + 1 := by omega
      rw [O.band_succ_succ]
      exact L.erase_dbl_inner _ _ (L.isLeftEnd_band h (by omega))

/-- A crossing of parallel chords of a band slides to their other ends. -/
theorem band_cross (o : Bool) (i j l : ℕ) (s : O.St) (h : l ≤ O.size s) :
    O.cross o (l + i) (O.band (i + 2 + j) l s) =
      O.cross o (l + i + 2 + (j + j)) (O.band (i + 2 + j) l s) := by
  rw [show i + 2 + j = i + j + 2 by omega, ← L.dbl_band_chord (i + j) i l s (by omega) h]
  have e := L.dbl_twist o (l + i) (O.band (i + j + 1) l s) (L.isLeftEnd_band h (by omega))
  rw [L.mate_band_inside h (by omega)] at e
  convert e using 2
  omega

/-- A maximum on left ends of parallel chords of a band leaves a minimum at their right ends. -/
theorem band_cap_left (i j l : ℕ) (s : O.St) (h : l ≤ O.size s) :
    O.cap (l + i) (O.band (i + 2 + j) l s) =
      O.cup (l + i + (j + j)) (O.band (i + j) l s) := by
  rw [show i + 2 + j = i + j + 2 by omega, ← L.dbl_band_chord (i + j) i l s (by omega) h]
  have e := L.dbl_cap_left (l + i) (O.band (i + j + 1) l s) (L.isLeftEnd_band h (by omega))
  rw [L.erase_band_chord (i + j) i l s (by omega) h, L.mate_band_inside h (by omega)] at e
  convert e using 2
  omega

/-- A maximum on right ends of parallel chords of a band leaves a minimum at their left ends. -/
theorem band_cap_right (i j l : ℕ) (s : O.St) (h : l ≤ O.size s) :
    O.cap (l + i + 2 + (j + j)) (O.band (i + 2 + j) l s) =
      O.cup (l + i) (O.band (i + j) l s) := by
  rw [show i + 2 + j = i + j + 2 by omega, ← L.dbl_band_chord (i + j) i l s (by omega) h]
  have e := L.dbl_cap_right (l + i) (O.band (i + j + 1) l s) (L.isLeftEnd_band h (by omega))
  rw [L.erase_band_chord (i + j) i l s (by omega) h, L.mate_band_inside h (by omega)] at e
  convert e using 2
  omega

/-- Doubling the innermost of nested minima. -/
theorem dbl_nestedCup (n l : ℕ) (s : O.St) (h : l ≤ O.size s) :
    O.dbl (l + n) (O.run (nestedCupProg (n + 1)) l s) = O.run (nestedCupProg (n + 2)) l s := by
  rw [O.runProg_nestedCup_succ, O.runProg_nestedCup_succ (n + 1), O.runProg_nestedCup_succ,
    L.dbl_cup (l + n) _ (by rw [L.size_nestedCup h]; omega), Nat.add_assoc]

/-- A band may be turned around nested minima and maxima. -/
theorem band_turn : ∀ (n l : ℕ) (s : O.St), l ≤ O.size s →
    O.run (nestedCapProg n) l (O.band n (l + n) (O.run (nestedCupProg n) l s)) =
      O.band n l s := by
  intro n
  induction n with
  | zero => exact fun _ _ _ => rfl
  | succ n ih =>
    intro l s h
    cases n with
    | zero => exact L.lam_turn l s h
    | succ n =>
      have hU := L.size_nestedCup (n := n + 1) (l := l) (s := s) h
      have mU₁ : O.mate (O.run (nestedCupProg (n + 1)) l s) (l + n) = l + n + 1 := by
        rw [O.runProg_nestedCup_succ]
        exact (L.mate_cup (l + n) _ (by rw [L.size_nestedCup h]; omega)).1
      have hp₁ : O.IsLeftEnd (O.run (nestedCupProg (n + 1)) l s) (l + n) :=
        ⟨by omega, by omega⟩
      have eU := L.dbl_nestedCup n l s h
      generalize hs₁ : O.run (nestedCupProg (n + 1)) l s = U at hU mU₁ hp₁ eU
      have hB := L.size_band (k := n + 1) (l := l + n + 1) (s := U) (by omega)
      have mB₁ := L.mate_band_outside (k := n + 1) (l := l + n + 1) (x := l + n) (s := U)
        (by omega) (by omega)
      rw [mU₁, insertShift, if_pos (by omega), insertShift, if_neg (by omega)] at mB₁
      have mB₂ := L.mate_band_inside (k := n + 1) (l := l + n + 1) (j := 0) (s := U) (by omega)
        (by omega)
      rw [Nat.add_zero] at mB₂
      have eB := L.dbl_band (n + 1) (l + n + 1) (l + n) U (by omega) hp₁
      rw [mU₁, eU, insertShift, if_pos (by omega),
        show dblGap (l + n) (l + n + 1) (l + n + 1) = l + n + 2 by
          simp only [dblGap]; split_ifs <;> omega] at eB
      have hK := L.size_cap (i := l + n) (s := O.band (n + 1) (l + n + 1) U) (by omega)
      have mK := L.mate_cap (l + n) (O.band (n + 1) (l + n + 1) U) (by omega)
        (by rw [mB₁]; omega)
      rw [mB₁, mB₂] at mK
      simp only [genShift, Gen.arity, Gen.coarity] at mK
      rw [if_neg (by omega), if_neg (by omega)] at mK
      have mK' := L.mate_mate (O.cap (l + n) (O.band (n + 1) (l + n + 1) U))
        (x := l + n + 1 + 2 * (n + 1) + 0 - 2) (by omega)
      rw [mK] at mK'
      have eR := L.dbl_run (fits_nestedCapProg n) l (l + 3 * n + 1 - 1)
        (O.cap (l + n) (O.band (n + 1) (l + n + 1) U)) (by omega)
        ⟨by
            rw [show l + 3 * n + 1 - 1 = l + n + 1 + (2 * (n + 1) - 1 - 0) + 0 - 2 by omega, mK']
            omega,
          by
            rw [show l + 3 * n + 1 - 1 = l + n + 1 + (2 * (n + 1) - 1 - 0) + 0 - 2 by omega, mK']
            omega⟩
        (by omega)
        (by
          rw [show l + 3 * n + 1 - 1 = l + n + 1 + (2 * (n + 1) - 1 - 0) + 0 - 2 by omega, mK']
          omega)
      rw [if_neg (by omega), show l + 3 * n + 1 - 1 + 0 - (n + n) = l + n by omega,
        show dblGap (l + 3 * n + 1 - 1)
          (O.mate (O.cap (l + n) (O.band (n + 1) (l + n + 1) U)) (l + 3 * n + 1 - 1)) l = l by
          simp only [dblGap]; split_ifs <;> omega] at eR
      have eM := L.dbl_merge_nested (l + n) (O.band (n + 1) (l + n + 1) U) (by omega)
        (by rw [mB₂]; omega) (by rw [mB₂, mB₁]; omega)
      rw [mB₂, show l + n + 1 + (2 * (n + 1) - 1 - 0) - 2 = l + 3 * n + 1 - 1 by omega, eB] at eM
      rw [eM] at eR
      have eB' := L.dbl_band_chord n 0 (l + n + 2) (O.run (nestedCupProg (n + 2)) l s)
        (by omega) (by rw [L.size_nestedCup h]; omega)
      rw [Nat.add_zero] at eB'
      rw [eB'] at eR
      have hih := ih l s h
      rw [hs₁, ← Nat.add_assoc, O.runProg_nestedCap_succ] at hih
      rw [hih, ← O.band_succ_succ] at eR
      rw [show l + (n + 1 + 1) = l + n + 2 by omega, O.runProg_nestedCap_succ,
        O.runProg_nestedCap_succ, ← Nat.add_assoc]
      exact eR.symm

end LayeredLaws

end HandleCalculus.FreeBP
